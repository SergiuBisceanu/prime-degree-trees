import PrimeDegreeTrees.ExceptionalFibres

open Polynomial

namespace PrimeDegreeTrees.ExceptionalMaps

noncomputable section

/-- Degree of a rational function using its reduced numerator and denominator. -/
def coverDegree (f : RatFunc Qbar) := max f.num.natDegree f.denom.natDegree

theorem normalized_degree (k b : ℕ) (t : Qbar) (ht : Witness (k:Qbar) b t) :
    coverDegree (normalizedMap k b t)=2*k+b := by
  classical
  let A := zeroNumerator Qbar k b
  let D := poleDen k b t
  have cop : IsCoprime A D := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed Qbar Qbar _ _).mpr
    intro x
    by_cases hn : aeval x A=0
    · right
      have hh : x^(2*k)*(x-1)^b=0 := by simpa [A,zeroNumerator] using hn
      rcases mul_eq_zero.mp hh with h|h
      · have := pow_eq_zero h; subst x
        simpa [D,poleDen,poleQuadratic,q] using
          mul_ne_zero (pow_ne_zero b (neg_ne_zero.mpr ht.1))
            (pow_ne_zero k (separateRoots ht).1)
      · have := sub_eq_zero.mp (pow_eq_zero h); subst x
        simpa [D,poleDen,poleQuadratic,q] using
          mul_ne_zero (pow_ne_zero b (sub_ne_zero.mpr (Ne.symm ht.2.1)))
            (pow_ne_zero k (separateRoots ht).2.1)
    · exact Or.inl hn
  have G : GCDMonoid.gcd A D=1 := by
    rw [← normalize_gcd,normalize_eq_one]
    exact (gcd_isUnit_iff _ _).mpr cop
  have qrepr : poleQuadratic k b t=C 1*X^2+C (-h (k:Qbar) b t)*X+C (i (k:Qbar) b t) := by
    simp [poleQuadratic]; ring
  have Qdeg : (poleQuadratic k b t).natDegree=2 := by rw [qrepr,natDegree_quadratic one_ne_zero]
  have Qmon : (poleQuadratic k b t).Monic := by
    rw [Monic,qrepr,leadingCoeff_quadratic one_ne_zero]
  have DM : D.Monic := Monic.mul ((monic_X_sub_C t).pow b) (Qmon.pow k)
  have DA : A.natDegree=2*k+b := by
    unfold A zeroNumerator
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _))]
    simp only [natDegree_pow,natDegree_X,natDegree_X_sub_C,mul_one]
  have DD : D.natDegree=2*k+b := by
    dsimp [D,poleDen]
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (quadratic_ne_zero _ _ _))]
    simp [natDegree_pow,Qdeg]; omega
  change max (RatFunc.num (algebraMap Qbar[X] (RatFunc Qbar) A / algebraMap _ _ D)).natDegree
    (RatFunc.denom (algebraMap Qbar[X] (RatFunc Qbar) A / algebraMap _ _ D)).natDegree = _
  rw [RatFunc.num_div,RatFunc.denom_div _ DM.ne_zero,G]
  simp [DM.leadingCoeff,DA,DD]

def poleParameter (m : ℕ) (s : Qbar) : Qbar :=
  2*(-(m:Qbar)+(((m:Qbar)+3)/2)*s)/((m:Qbar)*(m+1))

private theorem parameter_field (m : ℕ) (hm : 5 ≤ m) (s : Qbar) :
    IntermediateField.adjoin ℚ {poleParameter m s}=IntermediateField.adjoin ℚ {s} := by
  have M : (m:Qbar)≠0 := by exact_mod_cast (show m≠0 by omega)
  have M1 : (m:Qbar)+1≠0 := by exact_mod_cast (show m+1≠0 by omega)
  have M3 : (m:Qbar)+3≠0 := by exact_mod_cast (show m+3≠0 by omega)
  have hL : (IntermediateField.adjoin ℚ {poleParameter m s}).fixingSubgroup =
      (IntermediateField.adjoin ℚ {s}).fixingSubgroup := by
    ext σ
    rw [fixes_adjoin,fixes_adjoin]
    simp only [poleParameter,map_div₀,map_mul,map_add,map_natCast,map_ofNat,map_one,map_neg]
    rw [div_left_inj' (mul_ne_zero M M1),mul_right_inj' (by norm_num : (2:Qbar)≠0),
      add_right_inj,mul_right_inj' (div_ne_zero M3 (by norm_num))]
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ {s}),
    ← hL,InfiniteGalois.fixedField_fixingSubgroup]

/-- Fibre multiplicities over a finite target value, including the point
at infinity in the source. Over the algebraic closure, a map is Belyi if
every point above a value other than 0, 1 or infinity has order at most one. -/
def finiteValueOrder (k b : ℕ) (t y : Qbar) : Option Qbar → ℕ
  | some x => rootMultiplicity x (zeroNumerator Qbar k b-C y*poleDen k b t)
  | none =>
    let A : Qbar[X] := (1-X)^b
    let B : Qbar[X] := (1-C t*X)^b*(1-C (h (k:Qbar) b t)*X+C (i (k:Qbar) b t)*X^2)^k
    rootMultiplicity 0 (A-C y*B)

def IsBelyiRational (k b : ℕ) (t : Qbar) : Prop :=
  0<coverDegree (normalizedMap k b t) ∧
  ∀ y : Qbar, y≠0 → y≠1 → ∀ x, finiteValueOrder k b t y x ≤ 1

theorem normalized_is_belyi {k b : ℕ} (hb : 0<b) (t : Qbar) (ht : Witness (k:Qbar) b t) :
    IsBelyiRational k b t := by
  refine ⟨by rw [normalized_degree _ _ _ ht]; omega,fun y hy hy' x => ?_⟩
  cases x with
  | some x => exact finite_fibre_simple k b t x y hy ht
  | none =>
    simp only [finiteValueOrder]
    rw [rootMultiplicity_eq_zero]
    · decide
    · simpa [IsRoot] using (sub_ne_zero.mpr (Ne.symm hy') : 1-y≠0)

/-- Every odd radicand $m \ge 5$ has a rational cover of degree $\frac{3(m+1)}{2}$.
Its three target-labelled fibre divisors have projective field of moduli Q(s)
and every finite point over every finite nonzero value is simple. -/
theorem uniform_cover (m : ℕ) (hm : 5 ≤ m) (ho : Odd m) (s : Qbar) (hs : s^2= -(m:Qbar)) :
    let k := (m+3)/2
    let b := (m-3)/2
    let t := poleParameter m s
    coverDegree (normalizedMap k b t)=3*(m+1)/2 ∧ IsBelyiRational k b t ∧
    rationalModuliField k b t=IntermediateField.adjoin ℚ {s} ∧
    fibreOrder k b t .one none=4 ∧
    ∀ x y : Qbar, y≠0 → rootMultiplicity x (zeroNumerator Qbar k b-C y*poleDen k b t) ≤ 1 := by
  dsimp only
  let k := (m+3)/2
  let b := (m-3)/2
  have odd := Nat.odd_iff.mp ho
  have K : (k:Qbar)=((m:Qbar)+3)/2 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast (show k*2=m+3 by dsimp [k]; omega)
  have B : (b:Qbar)=((m:Qbar)-3)/2 := by
    rw [eq_div_iff (by norm_num),eq_sub_iff_add_eq]
    exact_mod_cast (show b*2+3=m by dsimp [b]; omega)
  have h0 : 0<b := by dsimp [b]; omega
  have hk : b<k := by dsimp [b,k]; omega
  have hw : Witness (k:Qbar) b (poleParameter m s) := by
    rw [K,B]; exact witness_all m hm s hs
  change coverDegree (normalizedMap k b _) = _ ∧ IsBelyiRational k b _ ∧ rationalModuliField k b _ = _ ∧
    fibreOrder k b _ .one none=4 ∧ _
  refine ⟨?_,normalized_is_belyi h0 _ hw,?_,?_,fun x y hy => finite_fibre_simple k b _ x y hy hw⟩
  · rw [normalized_degree k b _ hw]; dsimp [b,k]; omega
  · rw [rationalModuliField_eq h0 hk _ hw,parameter_field m hm s]
  · exact order_four_at_infinity k b (by omega) h0 _ hw

/-- With x = k − b and y = k + b, the doubled degree is 3y + x.
For a prime radicand p > 3, its least possible value occurs only at (3,p). -/
theorem prime_family_optimality {p x y r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hx : 0 < x) (hxy : x < y) (hs : 3 * x * y = p * r ^ 2) :
    3 * p + 3 ≤ 3 * y + x ∧ (3 * y + x = 3 * p + 3 ↔ x = 3 ∧ y = p) := by
  have hd : p ∣ 3 * x * y := ⟨r ^ 2, hs⟩
  have hpy : p ≤ y := by
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 3) h
        omega
      · exact le_trans (Nat.le_of_dvd hx h) hxy.le
    · exact Nat.le_of_dvd (lt_trans hx hxy) h
  by_cases he : y = p
  · subst y
    have hsquare : 3 * x = r ^ 2 := by
      rw [mul_comm p] at hs
      exact Nat.eq_of_mul_eq_mul_right hp.pos hs
    have hthree : 3 ∣ r ^ 2 := ⟨x, hsquare.symm⟩
    obtain ⟨a, ha⟩ := Nat.prime_three.dvd_of_dvd_pow hthree
    have hxdiv : 3 ∣ x := by
      refine ⟨a ^ 2, ?_⟩
      rw [ha] at hsquare
      nlinarith only [hsquare]
    have := Nat.le_of_dvd hx hxdiv
    omega
  · omega

end
end PrimeDegreeTrees.ExceptionalMaps
