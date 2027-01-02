#!/usr/bin/env python3
"""Mail an operator about a failed cache unit using the local queued mailer."""

from email.message import EmailMessage
import os
import re
import socket
import subprocess
import sys


def health_details(unit):
    invocation = os.environ.get("MONITOR_INVOCATION_ID", "")
    if unit != "cache-origin-health.service" or not re.fullmatch(r"[0-9a-f]{32}", invocation):
        return []
    try:
        result = subprocess.run(
            ["/usr/bin/journalctl", "--no-pager", "-o", "cat", "-n", "8",
             "_SYSTEMD_UNIT=" + unit, "_SYSTEMD_INVOCATION_ID=" + invocation, "_TRANSPORT=stdout"],
            capture_output=True, encoding="utf-8", errors="replace", check=True, timeout=5,
        )
    except (OSError, subprocess.SubprocessError):
        return []
    # Include only messages produced by the capacity checks, never arbitrary logs.
    capacity = re.compile(
        r"(?:/|/srv/cache-origin): (?:bytes|inodes) (?:capacity unavailable|"
        r"at [0-9]{1,3}\.[0-9]% capacity \("
        r"(?:[0-9]{1,20}\.[0-9] MiB available of [0-9]{1,20}\.[0-9] MiB|"
        r"[0-9]{1,20} inodes available of [0-9]{1,20}), alert threshold 80%\))"
    )
    return [line for line in result.stdout.splitlines()
            if line == "cache filesystem is not mounted" or capacity.fullmatch(line)]


def main():
    if len(sys.argv) != 2 or not re.fullmatch(r"[A-Za-z0-9_.@:-]{1,200}", sys.argv[1]):
        raise SystemExit("Expected one systemd unit name")
    unit = sys.argv[1]
    message = EmailMessage()
    message["To"] = "edemaine@mit.edu"
    message["From"] = "cache-origin@complexitycache.csail.mit.edu"
    message["Subject"] = "Cache service failure: " + unit
    body = f"{unit} failed on {socket.getfqdn()}.\n"
    details = health_details(unit)
    if details:
        body += "\n" + "\n".join(details) + "\n\n"
    message.set_content(body + f"Inspect systemctl status {unit} and journalctl -u {unit}.\n"
                        "For capacity alerts check bytes, inodes and the Postfix mail queue.\n")
    subprocess.run(["/usr/sbin/sendmail", "-t", "-oi"], input=message.as_bytes(), check=True, timeout=30)


if __name__ == "__main__":
    main()
