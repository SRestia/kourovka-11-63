# Reproducing the proof checks

Use Git, elan with the toolchain in `lean-toolchain` (Lean 4.33.1), and Python 3.8 or later. In a fresh clone run:

```sh
lake exe cache get
python tools/verify.py
```

On systems where Python 3 is named `python3`, use that executable. The manifest pins mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. A matching dependency cache can be reused. An empty project build directory ensures every project module is recompiled.

The verifier checks SHA-256 hashes, the mathlib revision, the modular build, printed theorem types and axiom dependencies. It checks a negative control which intentionally gives the four-argument theorem where Lean expects the unconditional answer. It then regenerates the expected standalone text in memory, compares it with the distributed file and compiles the latter directly. To regenerate after editing modules, run `python standalone/build.py`. The main declarations retain their explicit mathematical premises in both presentations.

To compile the English manuscript, run `pdflatex moldavanskii-11-63.tex` twice from `paper/`. The public package contains both the source and the resulting PDF.

The first public source commit was also checked from two independent HTTPS clones on native Windows and on Linux/WSL. Both builds reused pinned third-party dependencies and started with no compiled project modules. [Windows transcript](verification/public-clone-windows.txt) · [Linux transcript](verification/public-clone-linux.txt)
