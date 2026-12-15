#!/usr/bin/env python3
"""pc.py evict|warm FILE... : drop clean page-cache pages of FILEs
(posix_fadvise DONTNEED); `warm` then reads them back with read()."""
import os, sys
mode, files = sys.argv[1], sys.argv[2:]
for p in files:
    fd = os.open(p, os.O_RDONLY)
    os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
    if mode == "warm":
        while os.read(fd, 1 << 20):
            pass
    os.close(fd)
