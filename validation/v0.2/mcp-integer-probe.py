"""Focused protocol diagnostic: invalid integer inputs must reach rejection."""
import asyncio
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.test_mcp import MCPStdioTests

async def main():
    case = MCPStdioTests('test_initialize_discover_call_and_reopen')
    case.setUp()
    accepted = []
    try:
        async with case.session() as client:
            await client.call_tool('fact', {'key': 'version', 'text': 'v1'})
            await client.call_tool('fact', {'key': 'version', 'text': 'v2'})
            for tool in ('lookup', 'verify'):
                for field in ('revision', 'max_reads'):
                    for value in (True, 1.0, '1'):
                        args = {'keys': ['version']} if tool == 'lookup' else {'claims': [{'key': 'version', 'exists': True}]}
                        args[field] = value
                        result = await client.call_tool(tool, args)
                        record = {'tool': tool, 'field': field, 'input': value, 'input_type': type(value).__name__, 'rejected': result.isError}
                        if not result.isError:
                            payload = case.payload(result)
                            record.update(returned_revision=payload['revision'], reads_used=payload['reads_used'])
                            accepted.append(record)
                        print(json.dumps(record), flush=True)
        assert not accepted, f'{len(accepted)} invalid integer arguments were coerced and accepted'
    finally:
        case.doCleanups()

asyncio.run(main())
