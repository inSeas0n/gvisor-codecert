module github.com/inSeas0n/gvisor-codecert/go/live

go 1.27.4

require (
	golang.org/x/sys v0.50.0
	gvisor.dev/gvisor v0.0.0
)

replace (
	golang.org/x/sys => ../compat/xsys
	gvisor.dev/gvisor => ../../third_party/gvisor
)
