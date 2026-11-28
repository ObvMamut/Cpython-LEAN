"""Compare two bench_format.py result files: baseline first, then the patched build."""
import json
import sys


def main():
    base, new = (json.load(open(p)) for p in sys.argv[1:3])
    print(f"{'case':28s} {'base ns':>9s} {'new ns':>9s} {'speedup':>8s}")
    for key, b in base["ns_per_call"].items():
        n = new["ns_per_call"].get(key)
        if n is None:
            continue
        print(f"{key:28s} {b:9.1f} {n:9.1f} {b / n:7.2f}x")


if __name__ == "__main__":
    main()
