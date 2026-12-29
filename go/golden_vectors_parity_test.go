package gvisorcodecert

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestGvisorLiveParityAndWitnesses(t *testing.T) {
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	repoRoot := filepath.Dir(wd)
	gvisorRoot := filepath.Join(repoRoot, "third_party", "gvisor")
	if _, err := os.Stat(filepath.Join(gvisorRoot, "pkg", "bpf", "interpreter.go")); err != nil {
		t.Fatalf("SETUP_ERROR: missing read-only upstream pin at %s: %v", gvisorRoot, err)
	}

	ovPath, err := BuildGvisorOverlay(gvisorRoot, t.TempDir())
	if err != nil {
		t.Fatalf("SETUP_ERROR: build overlay: %v", err)
	}

	args := []string{"test", "-mod=readonly", "-count=1", "-v", "-overlay=" + ovPath}
	if raceDetectorEnabled {
		args = append(args, "-race")
	}
	args = append(args, ".")

	cmd := exec.Command("go", args...)
	cmd.Dir = filepath.Join(wd, "live")
	env := os.Environ()
	env = append(env, "GOWORK=off", "GOPROXY=off", "GOTOOLCHAIN=local")
	cmd.Env = env

	out, err := cmd.CombinedOutput()
	t.Logf("live gVisor suite (race=%v):\n%s", raceDetectorEnabled, string(out))
	if err != nil {
		t.Fatalf("live gVisor suite failed: %v", err)
	}
	if !strings.Contains(string(out), "PARITY_OK: 160/160") {
		t.Fatalf("expected PARITY_OK: 160/160 marker in live test output")
	}
}
