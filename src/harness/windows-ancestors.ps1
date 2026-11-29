# Run in a console-less helper so probing an ancestor's console never changes hook stdio.
$ErrorActionPreference = 'Stop'
[Console]::OutputEncoding = New-Object System.Text.UTF8Encoding($false)
Add-Type -TypeDefinition @'
using System;
using System.Runtime.InteropServices;
public static class TaskMemProcess {
    [DllImport("kernel32.dll")] public static extern bool AttachConsole(uint pid);
    [DllImport("kernel32.dll")] public static extern bool FreeConsole();
    [DllImport("shell32.dll", CharSet = CharSet.Unicode)]
    static extern IntPtr CommandLineToArgvW(string command, out int count);
    [DllImport("kernel32.dll")] static extern IntPtr LocalFree(IntPtr allocation);

    public static string[] Arguments(string command) {
        int count;
        IntPtr argv = CommandLineToArgvW(command, out count);
        if (argv == IntPtr.Zero) throw new InvalidOperationException("unavailable argv");
        try {
            string[] result = new string[count];
            for (int i = 0; i < count; i++)
                result[i] = Marshal.PtrToStringUni(Marshal.ReadIntPtr(argv, i * IntPtr.Size));
            return result;
        } finally { LocalFree(argv); }
    }
}
'@
$probe = Get-CimInstance Win32_Process -Filter "ProcessId=$PID"
$child = Get-CimInstance Win32_Process -Filter "ProcessId=$($probe.ParentProcessId)"
if (!$child) { exit 1 }
# Windows PowerShell can start attached to a hidden console even with CREATE_NO_WINDOW.
# Release it before probing. Output is redirected to the harness pipe.
[void][TaskMemProcess]::FreeConsole()
$chain = @()
while ($child.ParentProcessId) {
    $parent = Get-CimInstance Win32_Process -Filter "ProcessId=$($child.ParentProcessId)"
    # Windows retains the original parent PID after exit. A newer process reused that PID.
    if (!$parent -or $parent.CreationDate -gt $child.CreationDate -or
        $parent.SessionId -ne $child.SessionId) { break }
    if (!$parent.CommandLine -or $chain.Length -ge 128) { exit 1 }
    $console = [TaskMemProcess]::AttachConsole($parent.ProcessId)
    if ($console) { [void][TaskMemProcess]::FreeConsole() }
    $chain += @{ args = [TaskMemProcess]::Arguments($parent.CommandLine); tty = [int]$console }
    $child = $parent
}
ConvertTo-Json -InputObject $chain -Depth 4 -Compress
