# Prime-degree trees in Lean

The [paper](../prime-degree-trees.pdf) proves that for every prime $p>37$ the least degree of a dessin with field of moduli $\mathbb{Q}(\sqrt{-p})$ is $p$. A plane tree attains it. The [four inputs](#scope-of-the-minimum-theorem) to the minimum theorem are explicit hypotheses in Lean.

The main construction is `PrimeDegreeTrees.triple_realizes_projective_field` in [Projective.lean](PrimeDegreeTrees/Projective.lean). Give it positive integers $u<v<w$ with $uv+uw+vw=p$ and a square root $s$ of $-p$ in an algebraic closure of the rationals. It proves the existence of a polynomial of degree $p$ whose finite critical values belong to $\{0,1\}$ and whose projective field of moduli is exactly $\mathbb Q(s)$. A finite critical value is tested over the algebraic closure of the coefficient field. The Galois stabilizer allows every invertible Möbius substitution on the source.

For the second construction, `PrimeDegreeTrees.ExceptionalMaps.uniform_cover` builds an explicit rational function for every odd integer $m≥5$. Lean checks its reduced degree $\frac{3(m+1)}{2}$, the Belyi condition at every point of the projective line, the order four at infinity and the field of moduli $\mathbb Q(\sqrt{-m})$. Taking $m=13,37$ gives degrees $21,57$. Here the projective class is represented by the multiplicities in the three labelled fibres. An invertible Möbius map must carry each of these divisors to its counterpart.

| What Lean checks | Where |
| --- | --- |
| The reduced-form bijection and the exact count $R_p=2+2N_p$ | [Forms.lean](PrimeDegreeTrees/Forms.lean) |
| The moment identities, logarithmic derivative, degree and critical values of the explicit polynomial | [Maps.lean](PrimeDegreeTrees/Maps.lean), [Belyi.lean](PrimeDegreeTrees/Belyi.lean) |
| The irreducibility of $X^2+p$, its root, and the action on the coefficients | [QuadraticField.lean](PrimeDegreeTrees/QuadraticField.lean) |
| Uniqueness of the normalized factors, rigidity under affine substitution, and computation of the Galois fixed field | [Rigidity.lean](PrimeDegreeTrees/Rigidity.lean), [Moduli.lean](PrimeDegreeTrees/Moduli.lean) |
| Equivalence under projective substitutions equals affine equivalence for nonconstant polynomials | [Projective.lean](PrimeDegreeTrees/Projective.lean) |
| For primes $p>7$ congruent to $3$ modulo $4$, the explicit ordered triple exists, including at $p=11$ | [Minimum.lean](PrimeDegreeTrees/Minimum.lean) |
| At $p=13,37$, every distinct positive three-branch passport of total degree $p$ has nonsquare product | [Exceptions.lean](PrimeDegreeTrees/Exceptions.lean) |
| The uniform pole parameter, the nonzero cleared logarithmic derivative, disjoint roots, and recovery of the pole parameter from the normalized rational function | [ExceptionalMaps.lean](PrimeDegreeTrees/ExceptionalMaps.lean) |
| The exact fourth-order zero above one in the reciprocal chart | [Fourfold.lean](PrimeDegreeTrees/Fourfold.lean) |
| Simplicity over nonzero finite values in the finite chart and the Galois stabilizer of the three actual fibre divisors under projective substitutions | [ExceptionalFibres.lean](PrimeDegreeTrees/ExceptionalFibres.lean) |
| Degree after cancellation in mathlib’s rational function field, the Belyi predicate in both charts, the uniform degree and moduli-field theorem, and the arithmetic proof of optimality within this family | [UniformBound.lean](PrimeDegreeTrees/UniformBound.lean) |

## Scope of the minimum theorem

`minimum_of_classical_inputs` proves that $p$ is the least realizable degree for $p>7$ outside $13,37$, conditional on the following named inputs.

* `gauss` identifies the reduced-form count with mathlib's ideal class number of $\mathbb Q(\sqrt{-p})$ when $p\equiv 1 \pmod{4}$.
* `kenku` classifies the primes in that congruence class for which the class number is two.
* `polynomial_degrees` embeds the constructed polynomial covers into the set of degrees of dessins with the specified moduli field.
* `ramification` is the consequence of Beckmann's theorem that $p\mid d!$ for every degree $d$ in that set. Lean proves $p\le d$ from this divisibility.

The theorem statements expose all four assumptions. The class-number counts in the other two residue classes use the classical conductor-two evaluations as hypotheses of `counts_of_classical_inputs`. The paper supplies the equivalence between the three labelled fibre divisors and the corresponding rational cover, the identification with dessins, the monodromy and reduction arguments, and the small-degree catalogue results.

`Audit.lean` prints the transitive axiom dependencies of the constructions and theorems listed there. The only foundations used are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

## Build instructions

Run these commands from the `lean/` directory with Elan installed. The toolchain file selects Lean 4.24.0. The manifest pins mathlib to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

From the repository root, build the [paper](../prime-degree-trees.pdf) with `tectonic prime-degree-trees.tex`. To construct the example for $p=61$ and repeat the [finite checks](../checks/prime_degree_trees.py), run

```sh
python3 checks/prime_degree_trees.py 61
python3 checks/prime_degree_trees.py --check
```

Optional [BelyiDB](https://github.com/michaelmusty/BelyiDB/tree/aa663d2aded41c6844f3237ac26f687f7382bda3) checks

```sh
python3 checks/prime_degree_trees.py --census /path/to/BelyiDB --census-seven /path/to/BelyiDB
```
