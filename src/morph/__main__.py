"""Allow invocation via `python3 -m src.morph <command>`."""

import sys

from .cli import main

if __name__ == "__main__":
    sys.exit(main())
