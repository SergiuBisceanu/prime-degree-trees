import PrimeDegreeTrees.Projective

open Polynomial

namespace PrimeDegreeTrees

/-- In the congruence class 3 mod 4, Zapponi's triple (1,3,(p-3)/4)
already works. At p=11 its last two entries must be interchanged. -/
theorem triple_of_three_mod_four {p : ℕ} (hp : p.Prime) (hg : 7<p)
    (hmod : p % 4=3) : Nonempty (Triple p) := by
  by_cases h11 : p=11
  · subst p; exact ⟨⟨1,2,3,by decide,by decide,by decide,by decide⟩⟩
  have h15 : p≠15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ hp)
  exact ⟨⟨1,3,p/4,by decide,by decide,by omega,by omega⟩⟩

/-- Counts of conjugate pairs, assuming the three classical class-number
evaluations of the number of reduced forms. -/
theorem counts_of_classical_inputs {p : ℕ} [NeZero p] (hp : p.Prime) (hg : 3<p)
    (gauss : p%4=1 → Nat.card (Reduced p)=fieldClassNumber p)
    (conductorInert : p%8=3 → Nat.card (Reduced p)=4*fieldClassNumber p)
    (conductorSplit : p%8=7 → Nat.card (Reduced p)=2*fieldClassNumber p) :
    (p%4=1 → Nat.card (Triple p)=(fieldClassNumber p-2)/2) ∧
    (p%8=3 → Nat.card (Triple p)=2*fieldClassNumber p-1) ∧
    (p%8=7 → Nat.card (Triple p)=fieldClassNumber p-1) := by
  have h := reduced_count hp hg
  exact ⟨fun hm => by have := gauss hm; omega,
    fun hm => by have := conductorInert hm; omega,
    fun hm => by have := conductorSplit hm; omega⟩

/-- The arithmetic and geometric inputs remaining for arbitrary dessins are
explicit. D is the set of realizable degrees for the marked target and the
specified quadratic field. Beckmann's ramification theorem implies the last
hypothesis because degree-d monodromy is a subgroup of S_d. -/
theorem minimum_of_classical_inputs {p : ℕ} [NeZero p] (hp : p.Prime) (hg : 7<p)
    (h13 : p≠13) (h37 : p≠37) (s : Qbar) (hs : s^2= -(p:Qbar)) (D : Set ℕ)
    (gauss : p%4=1 → Nat.card (Reduced p)=fieldClassNumber p)
    (kenku : p%4=1 → fieldClassNumber p=2 → p=5 ∨ p=13 ∨ p=37)
    (polynomial_degrees : ∀ f : Qbar[X], BelyiPolynomial f →
      projectiveModuliField f=IntermediateField.adjoin ℚ {s} → f.natDegree ∈ D)
    (ramification : ∀ d ∈ D, p ∣ d.factorial) : IsLeast D p := by
  have two : p%2=1 := (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  have ht : Nonempty (Triple p) := by
    by_cases h : p%4=1
    · exact exists_triple_of_class_number_inputs hp (by omega) (by omega) h13 h37
        (gauss h) (kenku h)
    · exact triple_of_three_mod_four hp hg (by omega)
  obtain ⟨T⟩ := ht
  obtain ⟨f,hd,hB,hF⟩ := triple_realizes_projective_field T s hs
  exact ⟨hd ▸ polynomial_degrees f hB hF,fun d h => hp.dvd_factorial.mp (ramification d h)⟩

end PrimeDegreeTrees
