import PrimeDegreeTrees.QuadraticField

open Polynomial

namespace PrimeDegreeTrees

variable {K : Type*} [Field K]

/-- Every finite critical value, tested over the algebraic closure, is 0 or 1. -/
def BelyiPolynomial (f : K[X]) : Prop :=
  0 < f.natDegree ∧ ∀ z : AlgebraicClosure K, aeval z f.derivative = 0 →
    aeval z f = 0 ∨ aeval z f = 1

private theorem factor_degree (k : K) (hk : k ≠ 0) : (linearFactor k).natDegree=1 := by
  have he : linearFactor k = C (-k)*X+C 1 := by simp [linearFactor]; ring
  rw [he,natDegree_linear (neg_ne_zero.mpr hk)]

theorem shabat_degree (a b c : ℕ) (α β : K) (ha : α≠0) (hb : β≠0) :
    (shabat a b c α β).natDegree = a+b+c := by
  have nz (k : K) (hk : k≠0) : linearFactor k ≠ 0 := by
    intro he
    have := factor_degree k hk
    simp [he] at this
  unfold shabat
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ (nz 1 one_ne_zero))
    (pow_ne_zero _ (nz α ha))) (pow_ne_zero _ (nz β hb)),
    natDegree_mul (pow_ne_zero _ (nz 1 one_ne_zero)) (pow_ne_zero _ (nz α ha))]
  simp [natDegree_pow,factor_degree,ha,hb]

theorem shabat_is_belyi [CharZero K] (a b c : ℕ) (α β : K)
    (ha : α≠0) (hb : β≠0) (hp : 0<a+b+c)
    (h₁ : (a:K) + b*α + c*β = 0) (h₂ : (a:K) + b*α^2 + c*β^2 = 0) :
    BelyiPolynomial (shabat a b c α β) := by
  refine ⟨by rwa [shabat_degree _ _ _ _ _ ha hb], ?_⟩
  intro z hz
  have h := congrArg (aeval z) (derivative_identity a b c α β h₁ h₂)
  have hc : ((a+b+c:ℕ):K)*α*β ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hp.ne') ha) hb
  have hc' : algebraMap K (AlgebraicClosure K) (((a+b+c:ℕ):K)*α*β) ≠ 0 :=
    (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hc
  simp only [map_mul,map_neg,map_pow,aeval_C,aeval_X,hz,mul_zero] at h
  rcases mul_eq_zero.mp h.symm with hh|hf
  · have zz : z=0 := by
      rcases mul_eq_zero.mp hh with hk|hz'
      · apply (hc' _).elim
        simpa only [map_mul] using neg_eq_zero.mp hk
      · exact pow_eq_zero hz'
    right; subst z
    simp [shabat,linearFactor]
  · exact Or.inl hf

/-- All triples in the arithmetic construction produce honest degree-p Belyi
polynomials over the specified quadratic number field. -/
theorem triple_gives_belyi {p : ℕ} [NeZero p] (t : Triple p) :
    ∃ f : (Quadratic p)[X], f.natDegree=p ∧ BelyiPolynomial f := by
  let s := AdjoinRoot.root (radicandPolynomial p)
  let u : Quadratic p := t.u
  let v : Quadratic p := t.v
  let w : Quadratic p := t.w
  have hpo : 0<p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hv : 0<t.v := Nat.lt_trans t.pos t.uv
  have hw : 0<t.w := Nat.lt_trans hv t.vw
  have huc : u≠0 := by dsimp [u]; exact_mod_cast t.pos.ne'
  have hvc : v≠0 := by dsimp [v]; exact_mod_cast hv.ne'
  have hwc : w≠0 := by dsimp [w]; exact_mod_cast hw.ne'
  have huv : u+v≠0 := by
    dsimp [u,v]; exact_mod_cast (show t.u+t.v≠0 by have := t.pos; omega)
  have hd : (p:Quadratic p) = u*v+u*w+v*w := by
    dsimp [u,v,w]; exact_mod_cast t.degree.symm
  have hs : s^2 = -(u*v+u*w+v*w) := by rw [← hd]; exact root_square p
  have hsu : s-u ≠ 0 := by
    intro he
    have he' : s=u := sub_eq_zero.mp he
    have h := root_square p
    change s^2 = -(p:Quadratic p) at h
    rw [he',eq_neg_iff_add_eq_zero] at h
    dsimp [u] at h
    have hc : t.u^2+p = 0 := by exact_mod_cast h
    omega
  have hsv : s+v ≠ 0 := by
    intro he
    have he' : s= -v := eq_neg_iff_add_eq_zero.mpr he
    have h := root_square p
    change s^2 = -(p:Quadratic p) at h
    rw [he',neg_sq,eq_neg_iff_add_eq_zero] at h
    dsimp [v] at h
    have hc : t.v^2+p = 0 := by exact_mod_cast h
    omega
  let α := alpha u v w s
  let β := beta u v w s
  have hα : α≠0 := div_ne_zero (mul_ne_zero hvc hsu) (mul_ne_zero hwc huv)
  have hβ : β≠0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr huc) hsv) (mul_ne_zero hwc huv)
  obtain ⟨h₁,h₂⟩ := moments u v w s hwc huv hs
  refine ⟨shabat (t.u*t.v) (t.u*t.w) (t.v*t.w) α β,?_,?_⟩
  · rw [shabat_degree _ _ _ _ _ hα hβ, t.degree]
  · apply shabat_is_belyi _ _ _ _ _ hα hβ (by rwa [t.degree])
    · push_cast; exact h₁
    · push_cast; exact h₂

end PrimeDegreeTrees
