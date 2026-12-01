import PrimeDegreeTrees.ExceptionalMaps

/-! Local order over 1, in the reciprocal coordinate at infinity. -/
namespace PrimeDegreeTrees.ExceptionalMaps
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- At a zero of F/B with B a unit, the order drops by one upon differentiation. -/
theorem wronskian_order (F B : K[X]) (hf : F ≠ 0) (h0 : F.IsRoot 0)
    (hb : B.eval 0 ≠ 0) :
    rootMultiplicity 0 (F.derivative*B-F*B.derivative)+1 = rootMultiplicity 0 F := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hf).mpr h0).ne'
  let S := F /ₘ (X:K[X])^(n+1)
  have he : X^(n+1)*S=F := by
    simpa [S,hn] using F.pow_mul_divByMonic_rootMultiplicity_eq 0
  have hs : S.eval 0 ≠ 0 := by
    simpa [S,hn] using eval_divByMonic_pow_rootMultiplicity_ne_zero 0 hf
  let V : K[X] := C ((n:K)+1)*S*B + X*(S.derivative*B-S*B.derivative)
  have hv : V.eval 0 ≠ 0 := by
    simpa [V] using mul_ne_zero (mul_ne_zero (by exact_mod_cast n.succ_ne_zero : (n:K)+1≠0) hs) hb
  have hV : V≠0 := by intro h; exact hv (by simp [h])
  have calcW : F.derivative*B-F*B.derivative=X^n*V := by
    rw [← he,derivative_mul,derivative_pow_succ,derivative_X,mul_one]
    dsimp [V]
    rw [pow_succ]
    ring
  rw [calcW,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hV),
    rootMultiplicity_eq_zero (show ¬ V.IsRoot 0 from hv),add_zero,hn]
  have hX := rootMultiplicity_X_sub_C_pow (R:=K) (0:K) n
  simp only [map_zero, sub_zero] at hX
  omega

private def L (a : K) : K[X] := 1-C a*X
private def revQ (H I : K) : K[X] := 1-C H*X+C I*X^2

/-- The order at infinity is the multiplicity at zero of the difference
of the numerator and denominator of G(1/X), both with constant term one. -/
theorem order_four_at_infinity (k b : ℕ) (hk : 0<k) (hb : 0<b) (t : K)
    (hw : Witness (k:K) (b:K) t) :
    let H := (b:K)*(1-t)/k
    let I := (b:K)*(1-t)*((b:K)*(1-t)-(k:K)*(1+t))/(2*(k:K)^2)
    rootMultiplicity 0 ((L (1:K))^b - (L t)^b*(revQ H I)^k) = 4 := by
  let H := (b:K)*(1-t)/k
  let I := (b:K)*(1-t)*((b:K)*(1-t)-(k:K)*(1+t))/(2*(k:K)^2)
  change rootMultiplicity 0 ((L (1:K))^b - (L t)^b*(revQ H I)^k) = 4
  let U := L (1:K)
  let V := L t
  let Q := revQ H I
  let A := U^b
  let B := V^b*Q^k
  have Wn : 2*(k:K)*t*I ≠ 0 := hw.2.2.1
  have bracket : C (b:K)*(C t-1)*Q+C (k:K)*U*V*(C H-2*C I*X) =
      C (-(2*(k:K)*t*I))*X^3 := by
    apply Polynomial.funext
    intro x
    simp only [U,V,Q,L,revQ,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_pow,eval_ofNat]
    by_cases hx : x=0
    · subst x
      simp [H]
      field_simp [show (k:K)≠0 by exact_mod_cast hk.ne']
      ring
    have e := hw.2.2.2 (1/x)
    change 2*(k:K)*(1/x-1)*(1/x-t)*((1/x)^2-H*(1/x)+I) +
      (b:K)*(1/x)*(1/x-t)*((1/x)^2-H*(1/x)+I) -
      (b:K)*(1/x)*(1/x-1)*((1/x)^2-H*(1/x)+I) -
      (k:K)*(1/x)*(1/x-1)*(1/x-t)*(2*(1/x)-H)=2*(k:K)*t*I at e
    field_simp [hx] at e
    apply (mul_left_inj' hx).mp
    linear_combination -e
  let unit := U^(b-1)*V^(b-1)*Q^(k-1)*C (-(2*(k:K)*t*I))
  have ev : unit.eval 0 ≠ 0 := by simpa [unit,U,V,Q,L,revQ] using neg_ne_zero.mpr Wn
  have un : unit≠0 := by intro h; exact ev (by simp [h])
  have w : A.derivative*B-A*B.derivative = X^3*unit := by
    have hU : U.derivative = -1 := by simp [U,L]
    have hV : V.derivative = -C t := by simp [V,L]
    have hQ : Q.derivative = -C H+2*C I*X := by simp [Q,revQ,derivative_pow, map_ofNat]; ring
    change (U^b).derivative*(V^b*Q^k)-U^b*(V^b*Q^k).derivative = X^3*unit
    simp only [derivative_mul,derivative_pow,hU,hV,hQ]
    dsimp [unit]
    have factor (f : K[X]) (n : ℕ) (hn : 0<n) : f^n=f^(n-1)*f := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1≤n from hn),pow_succ]
    rw [factor U b hb,factor V b hb,factor Q k hk]
    have lin : U*C t-V = C t-1 := by dsimp [U,V,L]; simp; ring
    linear_combination U^(b-1)*V^(b-1)*Q^(k-1)*bracket +
      C (b:K)*U^(b-1)*V^(b-1)*Q^(k-1)*Q*lin
  have wc : (A-B).derivative*B-(A-B)*B.derivative=X^3*unit := by
    rw [derivative_sub]; linear_combination w
  have wn : (X:K[X])^3*unit ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) un
  have diff : A-B≠0 := by intro h; apply wn; rw [← wc,h]; simp
  have root : (A-B).IsRoot 0 := by simp [IsRoot,A,B,U,V,Q,L,revQ]
  have evB : B.eval 0≠0 := by simp [B,V,Q,L,revQ]
  have result := wronskian_order (A-B) B diff root evB
  have hX := rootMultiplicity_X_sub_C_pow (R:=K) (0:K) 3
  rw [wc,rootMultiplicity_mul wn,rootMultiplicity_eq_zero (show ¬ unit.IsRoot 0 from ev)] at result
  change rootMultiplicity 0 (A-B)=4
  simp only [map_zero,sub_zero] at hX
  omega

end
end PrimeDegreeTrees.ExceptionalMaps
