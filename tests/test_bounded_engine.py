from fractions import Fraction
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

from taskmem import bounded_engine as engine, native_build


def reference_rational(payload, count, p, q, offset=0):
    result = Fraction(1, 2)
    rho = Fraction(p, q)
    for index in reversed(range(count)):
        result = rho * result + ((1 - rho) if (payload >> (offset + index)) & 1 else 0)
    return result


def reference_midpoint(payload, count):
    result = Fraction(1, 2)
    for index in reversed(range(count)):
        result = (result + ((payload >> index) & 1)) / 2
    return result


class BoundedEngineTests(unittest.TestCase):
    def test_no_implicit_build_and_argument_validation(self):
        with patch.object(engine, 'executable', return_value=Path('/nonexistent/bounded')):
            with self.assertRaisesRegex(ValueError, 'not built'):
                engine.push(0, 0, 0)
            with self.assertRaisesRegex(ValueError, 'not built'):
                engine.midpoint(0, 0)
        for args in [(1, 0, 0), (0, -1, 0), (0, 1, True), (0, 1, 2), (0, 4097, 0)]:
            with self.subTest(args=args), self.assertRaises(ValueError):
                engine.push(*args)
        for args in [(-1, 0), (0, -1), (0, 4097), (1 << 4096, 1), (True, 0)]:
            with self.subTest(args=args), self.assertRaises(ValueError):
                engine.midpoint(*args)

    def test_wrapper_uses_exact_results_and_rejects_malformed_output(self):
        with patch.object(engine, '_call', return_value=['5']) as call:
            self.assertEqual(engine.push(6, 3, 1), 5)
            call.assert_called_once_with('push', 6, 3, 1)
        with patch.object(engine, '_call', return_value=['5', '8']):
            self.assertEqual(engine.midpoint(1, 2), Fraction(5, 8))
        for result in ([], ['x'], ['9'], ['0', '8']):
            with patch.object(engine, '_call', return_value=result), self.assertRaises(OSError):
                engine.push(0, 2, 0)
        for result in ([], ['1'], ['1', '0'], ['1', '4'], ['9', '8']):
            with patch.object(engine, '_call', return_value=result), self.assertRaises(OSError):
                engine.midpoint(0, 2)

    @unittest.skipUnless(engine.executable().is_file(), 'explicit Lean build has not been run')
    def test_native_word_push_and_read_against_words(self):
        from itertools import product
        m = 3
        def rank(word):
            value = 0
            for symbol in reversed(word):
                value = 1 + symbol + m * value
            return value
        for length in range(3):
            for depth in range(length + 1):
                for word in product(range(m), repeat=depth):
                    for symbol in range(m):
                        self.assertEqual(engine.word_push(m, length, rank(word), symbol), rank(((symbol,) + word)[:length]))
                    for age in range(depth + 1):
                        self.assertEqual(engine.word_read(m, length, rank(word), age, length - age), list(reversed(word[age:])))
        maximum = 2**4097 - 2
        self.assertEqual(engine.word_push(2, 4096, maximum, 1), maximum)
        self.assertEqual(engine.word_read(2, 4096, maximum, 4095, 1), [1])

    def test_word_register_rejects_bad_wire_length_and_dimensions(self):
        with patch.object(engine, "_call", return_value=[]), self.assertRaises(OSError):
            engine.word_read(3, 2, 4, 0, 2)
        with patch.object(engine, "_call", return_value=["3"]), self.assertRaises(OSError):
            engine.word_read(3, 2, 1, 0, 1)
        with self.assertRaises(ValueError):
            engine.word_push(3, 2, 13, 0)
        with self.assertRaises(ValueError):
            engine.word_read(2, 2, 0, 1, 2)

    def test_rational_wrapper_and_sparse_read(self):
        with patch.object(engine, '_call', return_value=['5', '18']) as call:
            self.assertEqual(engine.midpoint_rational(5, 2, 1, 3, offset=1), Fraction(5, 18))
            call.assert_called_once_with('midpoint-rational', 5, 2, 1, 3, 1)
        with patch.object(engine, '_call', return_value=['1', '0', '1']) as call:
            self.assertEqual(engine.read_bits(5, [2, 1, 2]), [1, 0, 1])
            call.assert_called_once_with('read', 5, 2, 1, 2)
        with patch.object(engine, '_call', return_value=[]):
            self.assertEqual(engine.read_bits(0, []), [])
        for result in ([], ['1'], ['1', '0'], ['0', '18'], ['18', '18'], ['1', '9']):
            with patch.object(engine, '_call', return_value=result), self.assertRaises(OSError):
                engine.midpoint_rational(0, 2, 1, 3)
        with patch.object(engine, '_call', return_value=['2']), self.assertRaises(OSError):
            engine.read_bits(0, [0])
        for values in [(0, 0, 0, 2), (0, 0, 1, 1), (0, 0, 2, 2),
                       (0, 0, 1, 1 << 2048), (0, 4096, 1, 8),
                       (0, -1, 1, 2), (True, 0, 1, 2)]:
            with self.subTest(values=values), self.assertRaises(ValueError):
                engine.midpoint_rational(*values)
        for positions in ([True], [-1], [4096], [0] * 4097, '0'):
            with self.subTest(positions=positions), self.assertRaises(ValueError):
                engine.read_bits(0, positions)
        with self.assertRaises(ValueError):
            engine.midpoint_rational(0, 1, 1, 2, offset=4097)

    @unittest.skipUnless(engine.executable().is_file(), 'explicit Lean build has not been run')
    def test_native_rational_and_sparse_read_against_oracle(self):
        for payload in range(16):
            for count in range(5):
                for offset in range(3):
                    for p, q in ((1, 2), (1, 3), (2, 3), (3, 5), (4, 5)):
                        self.assertEqual(engine.midpoint_rational(payload, count, p, q, offset=offset),
                                         reference_rational(payload, count, p, q, offset))
            positions = [4, 0, 2, 2, 4095]
            self.assertEqual(engine.read_bits(payload, positions), [(payload >> i) & 1 for i in positions])
        self.assertEqual(engine.midpoint_rational(0, 4096, 1, 2), Fraction(1, 2 ** 4097))
        self.assertEqual(engine.midpoint_rational(7, 0, 1, 3, offset=4096), Fraction(1, 2))

    def test_build_uses_shared_nonblocking_wsl_lock_and_limits(self):
        with patch.object(engine, 'executable', return_value=Path('/missing/bounded')), \
             patch.object(Path, 'is_file', return_value=False), \
             patch.object(Path, 'mkdir'), patch.object(native_build.shutil, 'which', return_value='/bin/lake'), \
             patch.object(native_build.shutil, 'copyfile'), patch.object(native_build.tempfile, 'TemporaryDirectory') as temp, \
             patch.object(native_build.platform, 'release', return_value='microsoft'), \
             patch.dict(native_build.os.environ, {'XDG_RUNTIME_DIR': '/run/user/test'}), \
             patch.object(native_build.subprocess, 'run', return_value=subprocess.CompletedProcess([], 1)) as run:
            temp.return_value.__enter__.return_value = '/tmp/taskmem-test'
            with self.assertRaises(OSError):
                engine.build()
            command = run.call_args.args[0]
            self.assertEqual(command[0], 'systemd-run')
            self.assertEqual(command[-6:], ['flock', '-n', '/run/user/test/causal-memory-lean.lock', '/bin/lake', 'build', 'bounded'])
            self.assertIn('MemoryMax=1536M', command)
            self.assertIn('CPUQuota=100%', command)
            self.assertIn('--setenv=LEAN_NUM_THREADS=1', command)

    @unittest.skipUnless(engine.executable().is_file(), 'explicit Lean build has not been run')
    def test_native_against_independent_fraction_oracle(self):
        for width in range(6):
            for payload in range(1 << width):
                for bit in (0, 1):
                    self.assertEqual(engine.push(payload, width, bit),
                                     ((payload << 1) | bit) & ((1 << width) - 1))
                for count in range(6):
                    self.assertEqual(engine.midpoint(payload, count), reference_midpoint(payload, count))
        self.assertEqual(engine.midpoint(0, 0), Fraction(1, 2))
        self.assertEqual(engine.midpoint((1 << 4096) - 1, 4096),
                         reference_midpoint((1 << 4096) - 1, 4096))


if __name__ == '__main__':
    unittest.main()
