"""Run the four exact checks; print one summary line each and a final PASS/FAIL.  Logs go to logs/."""
import subprocess, sys, os, time
here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(here, "logs"), exist_ok=True)
allok = True
for name in ("check_f4.py", "check_f5.py", "check_f7.py", "check_deg13.py"):
    t0 = time.time()
    r = subprocess.run([sys.executable, "-X", "utf8", os.path.join(here, name)], capture_output=True, text=True, encoding="utf8", cwd=here)
    open(os.path.join(here, "logs", name.replace(".py", ".log")), "w", encoding="utf8").write(r.stdout + r.stderr)
    res = r.returncode == 0 and r.stdout.strip().endswith("PASS")
    allok = allok and res
    print("%-16s %s  (%.0fs)" % (name, "PASS" if res else "FAIL", time.time() - t0))
print("RESULT: " + ("PASS" if allok else "FAIL"))
sys.exit(0 if allok else 1)
