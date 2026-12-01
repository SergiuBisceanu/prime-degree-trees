import PrimeDegreeTrees.Moduli

open Polynomial

namespace PrimeDegreeTrees

/-- Homogenization of a polynomial in the coordinates [u:v] on P¹. -/
noncomputable def homogeneousValue (g : Qbar[X]) (u v : Qbar) : Qbar :=
  ∑ i ∈ Finset.range (g.natDegree+1), g.coeff i*u^i*v^(g.natDegree-i)

private theorem homogeneous_zero (g : Qbar[X]) (u : Qbar) :
    homogeneousValue g u 0=g.leadingCoeff*u^g.natDegree := by
  unfold homogeneousValue
  rw [Finset.sum_eq_single g.natDegree]
  · simp
  · intro j hj hne
    have hlt : j<g.natDegree := by have := Finset.mem_range.mp hj; omega
    rw [zero_pow (by omega : g.natDegree-j≠0),mul_zero]
  · simp

private theorem homogeneous_affine (g : Qbar[X]) (u v : Qbar) (hv : v≠0) :
    homogeneousValue g u v=g.eval (u/v)*v^g.natDegree := by
  rw [homogeneousValue,eval_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have H : i+(g.natDegree-i)=g.natDegree := by have := Finset.mem_range.mp hi; omega
  rw [div_pow]
  conv_rhs => arg 2; rw [← H]
  rw [pow_add]
  field_simp

/-- Equality of covers after any invertible Möbius substitution on the source.
The homogeneous identity also covers a matrix sending a finite point to infinity. -/
def ProjectivelyEquivalent (f g : Qbar[X]) : Prop :=
  ∃ a b c d : Qbar, a*d-b*c≠0 ∧ ∀ x : Qbar,
    homogeneousValue g (a*x+b) (c*x+d)=f.eval x*(c*x+d)^g.natDegree

/-- A projective transformation between two nonconstant polynomials is affine.
A finite pole of the transformation would map to infinity. -/
theorem projectively_equivalent_iff (f g : Qbar[X]) (hg : 0<g.natDegree) :
    ProjectivelyEquivalent f g ↔ AffineEquivalent f g := by
  constructor
  · rintro ⟨a,b,c,d,det,he⟩
    have hc : c=0 := by
      by_contra hn
      let x : Qbar := -d/c
      have den : c*x+d=0 := by dsimp [x]; field_simp; ring
      have num : a*x+b≠0 := by
        intro h
        apply det
        dsimp [x] at h
        field_simp [hn] at h
        linear_combination -h
      have ev := he x
      rw [den,homogeneous_zero,zero_pow hg.ne',mul_zero] at ev
      exact (mul_ne_zero (leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hg))
        (pow_ne_zero _ num)) ev
    subst c
    simp only [zero_mul,zero_add,mul_zero,sub_zero] at he det
    have hd := right_ne_zero_of_mul det
    have ha := left_ne_zero_of_mul det
    refine ⟨a/d,b/d,div_ne_zero ha hd,Polynomial.funext fun x => ?_⟩
    have ev := he x
    rw [homogeneous_affine _ _ _ hd] at ev
    simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X]
    convert (mul_left_inj' (pow_ne_zero g.natDegree hd)).mp ev using 2; ring
  · rintro ⟨k,t,hk,he⟩
    refine ⟨k,t,0,1,by simpa using hk,fun x => ?_⟩
    simp only [zero_mul,zero_add,homogeneous_affine g _ 1 one_ne_zero,div_one,one_pow,mul_one]
    simpa using congrArg (eval x) he

/-- Fixed field computed with the full projective action on the source. -/
noncomputable def projectiveModuliField (f : Qbar[X]) : IntermediateField ℚ Qbar :=
  IntermediateField.fixedField (Subgroup.closure
    {σ : Qbar ≃ₐ[ℚ] Qbar | ProjectivelyEquivalent f (f.map σ.toRingHom)})

theorem projectiveModuliField_eq {f : Qbar[X]} (hf : 0<f.natDegree) :
    projectiveModuliField f=polyModuliField f := by
  unfold projectiveModuliField polyModuliField
  congr 2
  ext σ
  apply projectively_equivalent_iff
  simpa using hf

theorem triple_realizes_projective_field {p : ℕ} (T : Triple p) (s : Qbar)
    (hs : s^2= -(p:Qbar)) :
    ∃ f : Qbar[X], f.natDegree=p ∧ BelyiPolynomial f ∧
      projectiveModuliField f=IntermediateField.adjoin ℚ {s} := by
  obtain ⟨f,hd,hB,hF⟩ := triple_realizes_field T s hs
  exact ⟨f,hd,hB,(projectiveModuliField_eq hB.1).trans hF⟩

end PrimeDegreeTrees
