#!/usr/bin/env python3
"""Fetch the TeX file of the corrected edition that tools/verify.py reads.

The file is not kept in this folder. It is taken, without a login, from the original
repository of the formalization at a fixed commit and checked against its SHA-256.
"""
import hashlib
import sys
import time
import urllib.request
from pathlib import Path

REPOSITORY = "nitromannitol/Dynamic-Dimensional-Reduction"
COMMIT = "93f9348ce6392ae733918b754f41c5dce1f90acb"
PATH = "paper/corrected-arxiv/dimred-corrected-arxiv.tex"
SHA256 = "806f174363fddf146ada5a571b93c02b95b9983dc294d00dac2e0db8c3b917eb"
TRIES = 3


def fetch(url):
    for attempt in range(1, TRIES + 1):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                return response.read()
        except OSError as error:
            print(f"download failed (try {attempt} of {TRIES}): {error}", file=sys.stderr)
            if attempt < TRIES:
                time.sleep(10 * attempt)
    sys.exit(f"could not download {url}")


def check(data, origin):
    found = hashlib.sha256(data).hexdigest()
    if found != SHA256:
        sys.exit(f"wrong SHA-256 of {origin}: expected {SHA256}, found {found}")


def main():
    target = Path(__file__).resolve().parent.parent / PATH
    if target.exists():
        check(target.read_bytes(), target)
        print(f"{PATH} is already there, SHA-256 as expected")
        return
    url = f"https://raw.githubusercontent.com/{REPOSITORY}/{COMMIT}/{PATH}"
    data = fetch(url)
    check(data, url)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    print(f"fetched {PATH}, SHA-256 as expected")


if __name__ == "__main__":
    main()
