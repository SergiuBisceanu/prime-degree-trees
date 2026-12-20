# Prime-degree trees for imaginary quadratic fields

Sergiu Alexandru Bîsceanu

[Read the paper (PDF)](prime-degree-trees.pdf) · [LaTeX source](prime-degree-trees.tex) · [Lean proofs and verification notes](lean/README.md)

How few edges does it take to draw a quadratic field? For every prime $p>37$, a plane tree with $p$ edges has field of moduli $\mathbb{Q}(\sqrt{-p})$. Beckmann’s ramification theorem rules out a smaller dessin on a surface of any genus.

The construction starts with three black vertices of valencies $uv$, $uw$ and $vw$ around a white centre. Reversing their cyclic order gives the conjugate tree. Their valencies have square product, so it remains to solve $uv+uw+vw=p$ with $0<u<v<w$. Reduced positive definite binary quadratic forms give both the triples and a count of the resulting mirror pairs. At $p=61$, the triple $(2,3,11)$ gives the two trees on the first page.

For every odd integer $m\ge5$, a second construction gives a rational Belyi map of degree $\frac{3(m+1)}{2}$ with field of moduli $\mathbb{Q}(\sqrt{-m})$. This gives upper bounds of $21$ and $57$ at $m=13$ and $37$. Both bounds are sharp within this three-pole family. The exact minima over all dessins remain open in the note.

## Reproduce the calculations

From the repository root, the first command recovers the trees for 61. The second verifies the two figures on pages 3 and 4 and runs the arithmetic checks through 2000. Both use the Python standard library.

```sh
python3 checks/prime_degree_trees.py 61
python3 checks/prime_degree_trees.py --check
```

For $\mathbb{Q}(\sqrt{-2})$ the minimum is eight when the source has genus zero or one. To reproduce the catalogue checks, clone the [Belyi database](https://github.com/michaelmusty/BelyiDB/tree/aa663d2aded41c6844f3237ac26f687f7382bda3) and run the following command with the path to that checkout.

```sh
python3 checks/prime_degree_trees.py --census /path/to/BelyiDB --census-seven /path/to/BelyiDB
```

With Tectonic installed, rebuild the illustrated paper with `tectonic prime-degree-trees.tex`. The [Lean project](lean/README.md) includes the pinned toolchain, build instructions, and an axiom audit. It verifies both constructions and their fields of moduli. The minimum over all dessins takes the classical class-number and ramification results and the passage from polynomial covers to dessins as explicit hypotheses.

The Lean certificates are produced by LLMs.
