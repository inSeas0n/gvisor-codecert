// Package unix provides minimal pure-Go Linux ABI constants for offline cross-platform
// compilation of gVisor's pkg/seccomp filter builder and BPF bytecode tests without kernel syscalls.
package unix

const (
	SYS_MMAP     = 9
	SYS_MPROTECT = 10
	SYS_PRCTL    = 157
	PROT_EXEC    = 0x4
)

// Errno mirrors unix.Errno for SetFilterInChild compilation without invoking host syscalls.
type Errno uintptr

const ENOTUNIQ Errno = 76

func (e Errno) Error() string { return "unix errno (offline test harness)" }

// RawSyscall6 fails closed when invoked outside a Linux kernel sandbox.
func RawSyscall6(trap, a1, a2, a3, a4, a5, a6 uintptr) (uintptr, uintptr, Errno) {
	return 0, 0, ENOTUNIQ
}
