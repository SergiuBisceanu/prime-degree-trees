# Prime-degree trees for imaginary quadratic fields

For every prime $p>37$, the least degree of a dessin with field of moduli $\mathbb{Q}(\sqrt{-p})$ is $p$. A plane tree attains it.

2026-12-01 · [Paper](prime-degree-trees.pdf) · [LaTeX](prime-degree-trees.tex) · [Lean proofs and assumptions](lean/README.md) · [Calculations](checks/prime_degree_trees.py)

```sh
python3 checks/prime_degree_trees.py 61
python3 checks/prime_degree_trees.py --check
```

Optional [BelyiDB](https://github.com/michaelmusty/BelyiDB/tree/aa663d2aded41c6844f3237ac26f687f7382bda3) checks

```sh
python3 checks/prime_degree_trees.py --census /path/to/BelyiDB --census-seven /path/to/BelyiDB
```

The Lean certificates are produced by LLMs.
