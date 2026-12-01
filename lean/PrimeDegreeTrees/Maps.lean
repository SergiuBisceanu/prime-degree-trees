import Mathlib

/-! Explicit identities for the Shabat polynomial over a field. In the
derivative identity no division by a polynomial or nonvanishing hypothesis
on the variable is needed. -/

namespace PrimeDegreeTrees

section Coefficients
variable {K : Type*} [Field K]

def alpha (u v w s : K) := v*(s-u)/(w*(u+v))
def beta (u v w s : K) := -u*(s+v)/(w*(u+v))

theorem moments (u v w s : K) (hw : w ≠ 0) (huv : u+v ≠ 0)
    (hs : s^2= -(u*v+u*w+v*w)) :
    u*v + u*w*alpha u v w s + v*w*beta u v w s = 0 ∧
    u*v + u*w*(alpha u v w s)^2 + v*w*(beta u v w s)^2 = 0 := by
  constructor
  · unfold alpha beta
    field_simp [hw,huv]
    ring
  · unfold alpha beta
    rw [div_pow, div_pow]
    have hD : (w*(u+v))^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hw huv)
    apply (mul_left_inj' hD).mp
    simp only [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hD]
    linear_combination u*v*w*(u+v) * hs

theorem coefficient_separation (u v w s : K) (hw : w ≠ 0) (huv : u+v ≠ 0) :
    alpha u v w s - beta u v w s = s/w := by
  unfold alpha beta
  field_simp [hw,huv]
  ring

theorem valency_product (u v w : K) : (u*v)*(u*w)*(v*w)=(u*v*w)^2 := by ring

end Coefficients

section Polynomial
open Polynomial
variable {K : Type*} [Field K]

noncomputable def linearFactor (k : K) : K[X] := 1 - C k * X

noncomputable def shabat (a b c : ℕ) (α β : K) : K[X] :=
  (linearFactor (1:K))^a * (linearFactor α)^b * (linearFactor β)^c

private theorem scale_derivative (k : K) (n : ℕ) :
    linearFactor k * derivative ((linearFactor k)^n) =
    -C ((n:K)*k) * (linearFactor k)^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow]
    simp only [Nat.succ_sub_one, linearFactor, derivative_sub, derivative_one,
      derivative_C_mul_X, zero_sub, Nat.cast_add, Nat.cast_one, map_mul, pow_succ]
    ring

/-- Cleared logarithmic derivative, a polynomial equality over any field. -/
theorem derivative_identity (a b c : ℕ) (α β : K)
    (h₁ : (a:K) + b*α + c*β = 0) (h₂ : (a:K) + b*α^2 + c*β^2 = 0) :
    linearFactor (1:K) * linearFactor α * linearFactor β * derivative (shabat a b c α β) =
    -C (((a+b+c:ℕ):K)*α*β) * X^2 * shabat a b c α β := by
  let L := linearFactor (1:K)
  let M := linearFactor α
  let N := linearFactor β
  have d₁ := scale_derivative (1:K) a
  have d₂ := scale_derivative α b
  have d₃ := scale_derivative β c
  simp only [mul_one] at d₁
  have first : C (a:K)+C (b:K)*C α+C (c:K)*C β = 0 := by
    simpa using congrArg (C : K → K[X]) h₁
  have second : C (a:K)+C (b:K)*(C α)^2+C (c:K)*(C β)^2 = 0 := by
    simpa using congrArg (C : K → K[X]) h₂
  have numerator :
      -C (a:K)*M*N - C ((b:K)*α)*L*N - C ((c:K)*β)*L*M =
      -C (((a+b+c:ℕ):K)*α*β)*X^2 := by
    dsimp [L,M,N,linearFactor]
    push_cast
    simp only [map_add,map_mul,map_one,one_mul]
    linear_combination ((1+C α+C β)*X-1)*first - X*second
  change L*M*N*derivative (L^a*M^b*N^c) = _*(L^a*M^b*N^c)
  rw [← numerator, derivative_mul, derivative_mul]
  change L*derivative (L^a) = -C (a:K)*L^a at d₁
  change M*derivative (M^b) = -C ((b:K)*α)*M^b at d₂
  change N*derivative (N^c) = -C ((c:K)*β)*N^c at d₃
  linear_combination M*N*M^b*N^c*d₁ + L*N*L^a*N^c*d₂ + L*M*L^a*M^b*d₃

end Polynomial
end PrimeDegreeTrees
