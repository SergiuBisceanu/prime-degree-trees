import PrimeDegreeTrees.Belyi

open Polynomial

namespace PrimeDegreeTrees

variable {K : Type*} [Field K]

private noncomputable def weighted (a b c : ℕ) (k l m : K) : K[X] :=
  (linearFactor k)^a * (linearFactor l)^b * (linearFactor m)^c

private theorem factor_ne_zero (k : K) : linearFactor k ≠ 0 := by
  intro he
  have := congrArg (eval (0:K)) he
  simp [linearFactor] at this

private theorem factor_mult [DecidableEq K] (k z : K) (hk : k≠0) (n : ℕ) :
    rootMultiplicity z ((linearFactor k)^n) = if z=k⁻¹ then n else 0 := by
  by_cases hz : z=k⁻¹
  · subst z
    have he : linearFactor k = C (-k)*(X-C k⁻¹) := by
      unfold linearFactor
      rw [mul_sub,map_neg,neg_mul,neg_mul,← map_mul,mul_inv_cancel₀ hk,map_one]
      ring
    rw [he,mul_pow,rootMultiplicity_mul]
    · rw [rootMultiplicity_eq_zero,rootMultiplicity_X_sub_C_pow]
      · simp
      · simp [IsRoot,hk]
    · exact mul_ne_zero (pow_ne_zero _ (by simpa using hk))
        (pow_ne_zero _ (X_sub_C_ne_zero _))
  · rw [if_neg hz,rootMultiplicity_eq_zero]
    intro h
    have hex : (1-k*z)^n=0 := by simpa [IsRoot,linearFactor] using h
    have hz' : k*z=1 := sub_eq_zero.mp (pow_eq_zero hex) |>.symm
    exact hz (by calc z = k⁻¹*(k*z) := by field_simp
                      _ = k⁻¹ := by rw [hz',mul_one])

private theorem weighted_mult [DecidableEq K] (a b c : ℕ) (k l m z : K)
    (hk : k≠0) (hl : l≠0) (hm : m≠0) :
    rootMultiplicity z (weighted a b c k l m) =
    (if z=k⁻¹ then a else 0) + (if z=l⁻¹ then b else 0) + (if z=m⁻¹ then c else 0) := by
  have H (k : K) (i : ℕ) := pow_ne_zero i (factor_ne_zero k)
  rw [weighted,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (H _ _) (H _ _)) (H _ _)),
    rootMultiplicity_mul (mul_ne_zero (H _ _) (H _ _)),factor_mult _ _ hk,
    factor_mult _ _ hl,factor_mult _ _ hm]

/-- A product of three distinct linear factors, with three distinguishable
positive multiplicities, uniquely determines each of its slopes. -/
private theorem weighted_injective (a b c : ℕ) (k l m k' l' m' : K)
    (hab : 0<a ∧ a<b ∧ b<c)
    (h₀ : k≠0 ∧ l≠0 ∧ m≠0) (h₀' : k'≠0 ∧ l'≠0 ∧ m'≠0)
    (hd : k≠l ∧ k≠m ∧ l≠m) (hd' : k'≠l' ∧ k'≠m' ∧ l'≠m')
    (he : weighted a b c k l m=weighted a b c k' l' m') :
    k=k' ∧ l=l' ∧ m=m' := by
  classical
  have atSlope (t : K) := congrArg (rootMultiplicity t⁻¹) he
  have get (t : K) :
      (if t=k then a else 0)+(if t=l then b else 0)+(if t=m then c else 0) =
      (if t=k' then a else 0)+(if t=l' then b else 0)+(if t=m' then c else 0) := by
    simpa [weighted_mult _ _ _ _ _ _ _ h₀.1 h₀.2.1 h₀.2.2,
      weighted_mult _ _ _ _ _ _ _ h₀'.1 h₀'.2.1 h₀'.2.2] using atSlope t
  obtain ⟨hab,hbc,hcd⟩ := hab
  obtain ⟨hkl,hkm,hlm⟩ := hd
  obtain ⟨hkl',hkm',hlm'⟩ := hd'
  have kfix : k=k' := by
    have h := get k
    simp [hkl,hkm] at h
    by_contra hn
    simp [hn] at h
    split_ifs at h <;> omega
  subst k'
  have lfix : l=l' := by
    have h := get l
    simp [Ne.symm hkl,hlm] at h
    by_contra hn
    simp [hn] at h
    split_ifs at h <;> omega
  subst l'
  have h := get m
  simp [Ne.symm hkm,Ne.symm hlm] at h
  by_cases he' : m=m'
  · exact ⟨rfl,rfl,he'⟩
  · simp [he'] at h
    omega

private theorem shabat_comp_scale (a b c : ℕ) (α β k : K) :
    (shabat a b c α β).comp (C k*X) = weighted a b c k (α*k) (β*k) := by
  have he (r : K) : (linearFactor r).comp (C k*X) = linearFactor (r*k) := by
    simp [linearFactor,map_mul]; ring
  simp [shabat,weighted,he]

/-- Affine equivalence of two normalized trees forces the affine change of
variable to be the identity and the two ordered coefficients to coincide. -/
theorem affine_rigidity [CharZero K] (a b c : ℕ) (α β γ δ k t : K)
    (hab : 0<a ∧ a<b ∧ b<c) (hk : k≠0)
    (hα : α≠0 ∧ β≠0 ∧ α≠1 ∧ β≠1 ∧ α≠β)
    (hγ : γ≠0 ∧ δ≠0 ∧ γ≠1 ∧ δ≠1 ∧ γ≠δ)
    (h₁ : (a:K)+b*α+c*β=0) (h₂ : (a:K)+b*α^2+c*β^2=0)
    (h₃ : (a:K)+b*γ+c*δ=0) (h₄ : (a:K)+b*γ^2+c*δ^2=0)
    (he : (shabat a b c γ δ).comp (C k*X+C t)=shabat a b c α β) :
    t=0 ∧ k=1 ∧ α=γ ∧ β=δ := by
  have d0 := congrArg (eval (0:K)) (derivative_identity a b c α β h₁ h₂)
  simp [linearFactor] at d0
  have at0 := congrArg (eval (0:K)) he
  simp [shabat,linearFactor] at at0
  have hvalue : eval t (shabat a b c γ δ)=1 := by simpa [shabat,linearFactor] using at0
  have der := congrArg (fun f : K[X] => eval (0:K) f.derivative) he
  dsimp only at der
  rw [derivative_comp] at der
  simp [eval_comp,d0,hk] at der
  have critical := congrArg (eval t) (derivative_identity a b c γ δ h₃ h₄)
  have hc : ((a+b+c:ℕ):K) ≠ 0 := by exact_mod_cast (show a+b+c≠0 by obtain ⟨_,_,_⟩ := hab; omega)
  push_cast at hc
  simp [der,hvalue,hc,hγ.1,hγ.2.1] at critical
  subst t
  simp only [map_zero,add_zero,shabat_comp_scale] at he
  change weighted a b c k (γ*k) (δ*k)=weighted a b c 1 α β at he
  have hd : k≠γ*k ∧ k≠δ*k ∧ γ*k≠δ*k := by
    constructor
    · intro he; exact hγ.2.2.1 ((mul_left_inj' hk).mp (by simpa using he.symm))
    constructor
    · intro he; exact hγ.2.2.2.1 ((mul_left_inj' hk).mp (by simpa using he.symm))
    · intro he; exact hγ.2.2.2.2 ((mul_left_inj' hk).mp he)
  obtain ⟨he₁,he₂,he₃⟩ := weighted_injective a b c _ _ _ _ _ _ hab
    ⟨hk,mul_ne_zero hγ.1 hk,mul_ne_zero hγ.2.1 hk⟩
    ⟨one_ne_zero,hα.1,hα.2.1⟩ hd
    ⟨Ne.symm hα.2.2.1,Ne.symm hα.2.2.2.1,hα.2.2.2.2⟩ he
  subst k
  exact ⟨rfl,rfl,by simpa using he₂.symm,by simpa using he₃.symm⟩

end PrimeDegreeTrees
