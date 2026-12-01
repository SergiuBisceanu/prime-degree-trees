import PrimeDegreeTrees.Forms
import PrimeDegreeTrees.Maps

open Polynomial

namespace PrimeDegreeTrees

noncomputable def radicandPolynomial (p : ℕ) : ℚ[X] := X^2 + C (p:ℚ)

theorem irreducible_radicand {p : ℕ} (h : 0 < p) :
    Irreducible (radicandPolynomial p) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [radicandPolynomial, natDegree_X_pow_add_C]; decide
  · intro x hx
    change eval x (X^2 + C (p:ℚ)) = 0 at hx
    simp at hx
    have : 0 < (p:ℚ) := by exact_mod_cast h
    nlinarith [sq_nonneg x]

instance (p : ℕ) [NeZero p] : Fact (Irreducible (radicandPolynomial p)) :=
  ⟨irreducible_radicand (Nat.pos_of_ne_zero (NeZero.ne p))⟩

/-- The actual number field Q(s) with s² = −p. -/
abbrev Quadratic (p : ℕ) := AdjoinRoot (radicandPolynomial p)

noncomputable def fieldClassNumber (p : ℕ) [NeZero p] : ℕ :=
  NumberField.classNumber (Quadratic p)

theorem root_square (p : ℕ) [NeZero p] :
    (AdjoinRoot.root (radicandPolynomial p))^2 = -(p : Quadratic p) := by
  have h := AdjoinRoot.mk_self (f := radicandPolynomial p)
  conv at h => lhs; arg 2; unfold radicandPolynomial
  simpa [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, eq_neg_iff_add_eq_zero] using h

/-- A Galois automorphism fixes the ordered normalized coefficients precisely
when it fixes the chosen square root. This is a statement about coefficients,
before quotienting polynomial maps by source isomorphisms. -/
theorem fixes_coefficients_iff {K : Type*} [Field K] (σ : K ≃+* K)
    (u v w s : K) (h₁ : σ u = u) (h₂ : σ v = v) (h₃ : σ w = w)
    (hw : w ≠ 0) (huv : u+v ≠ 0) :
    (σ (alpha u v w s) = alpha u v w s ∧ σ (beta u v w s) = beta u v w s) ↔ σ s = s := by
  constructor
  · rintro ⟨ha,hb⟩
    have h := congrArg σ (coefficient_separation u v w s hw huv)
    rw [map_sub,map_div₀,ha,hb,h₃,coefficient_separation u v w s hw huv] at h
    exact (div_left_inj' hw).mp h.symm
  · intro hs
    simp [alpha,beta,h₁,h₂,h₃,hs]

/-- Precisely the two external inputs used in the difficult congruence class:
Gauss's correspondence with the ideal class group and Kenku's theorem for
even fundamental discriminants. Both are hypotheses and have no project axioms. -/
theorem exists_triple_of_class_number_inputs {p : ℕ} [NeZero p]
    (hp : p.Prime) (hg : 3<p) (h5 : p≠5) (h13 : p≠13) (h37 : p≠37)
    (gauss : Nat.card (Reduced p) = fieldClassNumber p)
    (kenku : fieldClassNumber p = 2 → p=5 ∨ p=13 ∨ p=37) :
    Nonempty (Triple p) := by
  have hcard := reduced_count hp hg
  rw [gauss] at hcard
  by_contra ht
  haveI : IsEmpty (Triple p) := not_nonempty_iff.mp ht
  simp at hcard
  rcases kenku hcard with h|h|h <;> contradiction

end PrimeDegreeTrees
