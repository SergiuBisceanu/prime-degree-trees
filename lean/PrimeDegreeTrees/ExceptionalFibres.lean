import PrimeDegreeTrees.Fourfold
import PrimeDegreeTrees.Projective

open Polynomial

namespace PrimeDegreeTrees.ExceptionalMaps

noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def zeroNumerator (F : Type*) [Field F] (k b : ℕ) : F[X] :=
  X^(2*k)*(X-C 1)^b

private theorem scale_pow_derivative (f : F[X]) (n : ℕ) (x : F) :
    f.eval x*((f^n).derivative.eval x)=(n:F)*(f.derivative.eval x)*(f^n).eval x := by
  cases n with
  | zero => simp
  | succ n => rw [derivative_pow]; simp [pow_succ]; ring

/-- Every finite point over a nonzero finite value has multiplicity at most
one. The other point over one, at infinity, has multiplicity four. -/
theorem finite_fibre_simple (k b : ℕ) (t x y : F) (hy : y≠0) (hw : Witness (k:F) b t) :
    rootMultiplicity x (zeroNumerator F k b-C y*poleDen k b t) ≤ 1 := by
  let A := zeroNumerator F k b
  let D := poleDen k b t
  let U : F[X] := X
  let V : F[X] := X-C 1
  let T : F[X] := X-C t
  let Q := poleQuadratic k b t
  have E : Q.eval x=q (k:F) b t x := by simp [Q,poleQuadratic,q]
  have Ed : Q.derivative.eval x=2*x-h (k:F) b t := by
    simp [Q,poleQuadratic,derivative_pow]
  have Dg : D=(T^b)*(Q^k) := rfl
  have Ag : A=(U^(2*k))*(V^b) := rfl
  have H (y : F) : D.eval y=(y-t)^b*(q (k:F) b t y)^k := by simp [D,poleDen,poleQuadratic,q]
  have A0 (y : F) : A.eval y=y^(2*k)*(y-1)^b := by simp [A,zeroNumerator]
  have nonzero (he : A.eval x=y*D.eval x) : A.eval x≠0 := by
    intro hz
    have hd := (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hy
    obtain hx|hx := mul_eq_zero.mp ((A0 x).symm.trans hz)
    · have h := pow_eq_zero hx; subst x
      exact (mul_ne_zero (pow_ne_zero _ (by simpa using hw.1))
        (pow_ne_zero _ (separateRoots hw).1)) ((H 0).symm.trans hd)
    · have h := sub_eq_zero.mp (pow_eq_zero hx)
      subst x
      exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hw.2.1)))
        (pow_ne_zero _ (separateRoots hw).2.1)) ((H 1).symm.trans hd)
  have base : U.eval x=x ∧ V.eval x=x-1 ∧ T.eval x=x-t ∧
      U.derivative.eval x=1 ∧ V.derivative.eval x=1 ∧ T.derivative.eval x=1 := by
    simp [U,V,T]
  obtain ⟨u,v,z,ud,vd,zd⟩ := base
  have H1 := scale_pow_derivative U (2*k) x
  have H2 := scale_pow_derivative V b x
  have H3 := scale_pow_derivative T b x
  have H4 := scale_pow_derivative Q k x
  simp only [u,v,z,ud,vd,zd,E,Ed,Nat.cast_mul,Nat.cast_ofNat,mul_one] at H1 H2 H3 H4
  have wr : x*(x-1)*(x-t)*(q (k:F) b t x)*(A.derivative.eval x*D.eval x-
      A.eval x*D.derivative.eval x) = A.eval x*D.eval x*logNumerator (k:F) b t x := by
    rw [Ag,Dg]
    simp only [derivative_mul,eval_add,eval_mul]
    unfold logNumerator
    linear_combination
      ((x-1)*(x-t)*q (k:F) b t x*(V^b).eval x*(T^b).eval x*(Q^k).eval x)*H1 +
      (x*(x-t)*q (k:F) b t x*(U^(2*k)).eval x*(T^b).eval x*(Q^k).eval x)*H2 -
      (x*(x-1)*q (k:F) b t x*(U^(2*k)).eval x*(V^b).eval x*(Q^k).eval x)*H3 -
      (x*(x-1)*(x-t)*(U^(2*k)).eval x*(V^b).eval x*(T^b).eval x)*H4
  change rootMultiplicity x (A-C y*D) ≤ 1
  by_contra! h
  have nz : A-C y*D≠0 := by intro hz; rw [hz] at h; simp at h
  obtain ⟨hr,hr'⟩ := (one_lt_rootMultiplicity_iff_isRoot nz).mp h
  have he : A.eval x=y*D.eval x := sub_eq_zero.mp (by simpa [IsRoot] using hr)
  have he' : A.derivative.eval x=y*D.derivative.eval x :=
    sub_eq_zero.mp (by simpa [IsRoot,derivative_sub] using hr')
  have vanish : A.derivative.eval x*D.eval x-A.eval x*D.derivative.eval x=0 := by rw [he,he']; ring
  rw [vanish,mul_zero,hw.2.2.2] at wr
  have hd : D.eval x≠0 := by intro e; exact nonzero he (by simp [he,e])
  exact (mul_ne_zero (mul_ne_zero (nonzero he) hd) hw.2.2.1) wr.symm

theorem finite_one_simple (k b : ℕ) (t x : F) (hw : Witness (k:F) b t) :
    rootMultiplicity x (zeroNumerator F k b-poleDen k b t) ≤ 1 := by
  simpa using finite_fibre_simple k b t x 1 one_ne_zero hw

inductive Branch where
  | zero | pole | one

/-- At each projective point use the multiplicity in the actual fibre
polynomial. At infinity use the reciprocal coordinate. -/
def fibreOrder (k b : ℕ) (t : F) (z : Branch) : Option F → ℕ
  | some x =>
    let A := zeroNumerator F k b
    let B := poleDen k b t
    rootMultiplicity x (match z with | .zero => A | .pole => B | .one => A-B)
  | none =>
    let A : F[X] := (1-C (1:F)*X)^b
    let B : F[X] := (1-C t*X)^b*(1-C (h (k:F) b t)*X+C (i (k:F) b t)*X^2)^k
    rootMultiplicity 0 (match z with | .zero => A | .pole => B | .one => A-B)

open scoped Classical in
/-- Fractional linear change of coordinate on the projective line. -/
def mobiusPoint (a b c d : F) : Option F → Option F
  | none => if c=0 then none else some (a/c)
  | some x => if c*x+d=0 then none else some ((a*x+b)/(c*x+d))

/-- The projective isomorphism class of the three target-labelled fibre
divisors. Zero and pole divisors determine the function up to a scalar;
the fibre over one determines that scalar. -/
def FibreEquivalent (k b : ℕ) (t r : F) : Prop :=
  ∃ a B c d : F, a*d-B*c≠0 ∧ ∀ z x,
    fibreOrder k b t z x=fibreOrder k b r z (mobiusPoint a B c d x)

private theorem zero_order (k b : ℕ) (t x : F) [DecidableEq F] :
    fibreOrder k b t .zero (some x)=(if x=0 then 2*k else 0)+(if x=1 then b else 0) := by
  change rootMultiplicity x ((X:F[X])^(2*k)*(X-C 1)^b)=_
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (X_sub_C_ne_zero _))),mult_pow _ X_ne_zero,mult_pow _ (X_sub_C_ne_zero _)]
  have first := rootMultiplicity_X_sub_C (x:=x) (y:=(0:F))
  simp only [map_zero,sub_zero] at first
  rw [first,rootMultiplicity_X_sub_C]
  split_ifs <;> simp_all

/-- A projectivity matching the three labelled fibres fixes the unique
multiple point over one and each of the two zeros. The pole multiplicity
then recovers the parameter. -/
theorem fibre_equivalent_iff {k b : ℕ} (hb : 0<b) (hk : b<k) (t r : F)
    (ht : Witness (k:F) b t) (hr : Witness (k:F) b r) :
    FibreEquivalent k b t r ↔ t=r := by
  classical
  constructor
  · rintro ⟨a,B,c,d,det,he⟩
    have hc : c=0 := by
      by_contra hn
      have hh := he .one none
      have hfour : fibreOrder k b t .one none=4 := by
        exact order_four_at_infinity k b (by omega) hb t ht
      rw [hfour] at hh
      simp only [mobiusPoint,if_neg hn] at hh
      have hle : fibreOrder k b r .one (some (a/c)) ≤ 1 := finite_one_simple k b r (a/c) hr
      exact (by decide : ¬ (4:ℕ) ≤ 1) (hh ▸ hle)
    subst c
    simp only [mul_zero,sub_zero] at det
    have hd := right_ne_zero_of_mul det
    have aff (x : F) : mobiusPoint a B 0 d (some x)=some ((a*x+B)/d) := by
      simp [mobiusPoint,hd]
    have at0 := he .zero (some 0)
    rw [aff,zero_order,zero_order] at at0
    simp only [mul_zero,zero_add,if_neg zero_ne_one,add_zero] at at0
    have hB : B/d=0 := by
      by_contra hn
      rw [if_neg hn,zero_add] at at0
      split_ifs at at0 <;> omega
    have B0 : B=0 := (div_eq_zero_iff.mp hB).resolve_right hd
    subst B
    have at1 := he .zero (some 1)
    rw [aff,zero_order,zero_order] at at1
    simp only [mul_one,add_zero,if_neg one_ne_zero,zero_add] at at1
    have had : a/d=1 := by
      by_contra hn
      rw [if_neg hn,add_zero] at at1
      split_ifs at at1 <;> omega
    have ad : a=d := (div_eq_one_iff_eq hd).mp had
    have pole := he .pole (some t)
    rw [aff,ad,add_zero,mul_div_cancel_left₀ _ hd] at pole
    exact pole_order_recovers hb hk t r ht pole
  · rintro rfl
    refine ⟨1,0,0,1,by simp,fun z x => ?_⟩
    cases x <;> simp [mobiusPoint]

theorem conjugate_denominator (σ : Qbar ≃ₐ[ℚ] Qbar) (k b : ℕ) (t : Qbar) :
    (poleDen k b t).map σ.toRingHom=poleDen k b (σ t) := by
  simp [poleDen,poleQuadratic,h,i,map_ofNat]

private theorem conjugate_witness (σ : Qbar ≃ₐ[ℚ] Qbar) (k b : ℕ) (t : Qbar)
    (ht : Witness (k:Qbar) b t) : Witness (k:Qbar) b (σ t) := by
  refine ⟨by simpa using ht.1,by simpa using ht.2.1,?_,?_⟩
  · have H := (map_ne_zero σ.toRingHom).mpr ht.2.2.1
    simpa [i] using H
  · intro x
    have H := congrArg σ (ht.2.2.2 (σ.symm x))
    simpa [logNumerator,q,h,i,map_ofNat] using H

/-- Fixed field of the projective class of the three target-labelled
fibre divisors of the explicit rational map. -/
def rationalModuliField (k b : ℕ) (t : Qbar) : IntermediateField ℚ Qbar :=
  IntermediateField.fixedField (Subgroup.closure
    {σ : Qbar ≃ₐ[ℚ] Qbar | FibreEquivalent k b t (σ t)})

theorem rationalModuliField_eq {k b : ℕ} (hb : 0<b) (hk : b<k) (t : Qbar)
    (ht : Witness (k:Qbar) b t) : rationalModuliField k b t=IntermediateField.adjoin ℚ {t} := by
  let L := IntermediateField.adjoin ℚ {t}
  have eqSet : {σ : Qbar ≃ₐ[ℚ] Qbar | FibreEquivalent k b t (σ t)} =
      (L.fixingSubgroup : Set _) := by
    ext σ
    change FibreEquivalent k b t (σ t) ↔ σ ∈ (IntermediateField.adjoin ℚ {t}).fixingSubgroup
    rw [fixes_adjoin,fibre_equivalent_iff hb hk t (σ t) ht (conjugate_witness σ k b t ht)]
    exact eq_comm
  rw [rationalModuliField,eqSet,Subgroup.closure_eq,InfiniteGalois.fixedField_fixingSubgroup]

end
end PrimeDegreeTrees.ExceptionalMaps
