"""Install or refresh the local NS queue dispatcher in the current user's systemd."""
import os
from pathlib import Path
import shutil
import subprocess
import sys


def quote(value):
    return '"' + str(value).replace('%', '%%').replace('\\', '\\\\').replace('"', '\\"') + '"'


def main():
    script = Path(__file__).resolve().with_name("ns_service.py")
    units = Path.home() / ".config/systemd/user"
    units.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env.setdefault("XDG_RUNTIME_DIR", f"/run/user/{os.getuid()}")
    programs = ["lake", "git", "sbatch", "sacct", "squeue"]
    paths = [Path(sys.executable).parent]
    for program in programs:
        binary = shutil.which(program)
        if binary is None:
            raise ValueError(f"{program} missing")
        paths.append(Path(binary).parent)
    path = ":".join(dict.fromkeys([*map(str, paths), "/usr/local/bin", "/usr/bin", "/bin"]))
    session = {k: env[k] for k in ("ELAN_HOME", "LD_LIBRARY_PATH", "SLURM_CONF", "MUNGE_HOME") if k in env}
    session["PATH"] = path
    service = ["[Unit]", "Description=Dispatch reviewed NS migrations to Slurm", "", "[Service]",
               "Type=oneshot", *["Environment=" + quote(k + "=" + v) for k, v in session.items()],
               "ExecStart=" + quote(sys.executable) + " -Bu " + quote(script) + " tick", ""]
    timer = ["[Unit]", "Description=Check the NS migration queue every minute", "", "[Timer]",
             "OnStartupSec=15s", "OnUnitInactiveSec=60s", "AccuracySec=5s", "", "[Install]",
             "WantedBy=timers.target", ""]
    for suffix, lines in (("service", service), ("timer", timer)):
        (units / f"reaslib-ns-queue.{suffix}").write_text("\n".join(lines))
    for args in (["daemon-reload"], ["enable", "--now", "reaslib-ns-queue.timer"],
                 ["start", "reaslib-ns-queue.service"]):
        subprocess.run(["systemctl", "--user", *args], check=True, env=env)


if __name__ == "__main__":
    main()
