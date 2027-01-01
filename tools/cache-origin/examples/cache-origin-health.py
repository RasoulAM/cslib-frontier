#!/usr/bin/env python3
"""Fail when cache/OS bytes or inodes reach 80%, or the cache mount disappears."""

import os


def main():
    failed = False
    if not os.path.ismount("/srv/cache-origin"):
        print("cache filesystem is not mounted")
        return 1
    for path in ("/", "/srv/cache-origin"):
        usage = os.statvfs(path)
        for resource, available, total in (("bytes", usage.f_bavail, usage.f_blocks),
                                           ("inodes", usage.f_favail, usage.f_files)):
            if total <= 0:
                print(f"{path}: {resource} capacity unavailable")
                failed = True
            elif available * 100 <= total * 20:
                used = 100 * (total - available) / total
                if resource == "bytes":
                    available_mib = available * usage.f_frsize / (1 << 20)
                    total_mib = total * usage.f_frsize / (1 << 20)
                    free = f"{available_mib:.1f} MiB available of {total_mib:.1f} MiB"
                else:
                    free = f"{available} inodes available of {total}"
                print(f"{path}: {resource} at {used:.1f}% capacity ({free}, alert threshold 80%)")
                failed = True
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
