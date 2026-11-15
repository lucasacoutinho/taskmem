"""Allow `python -m taskmem` without installing a console entry point."""

from .cli import main

raise SystemExit(main())
