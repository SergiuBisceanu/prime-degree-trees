import PrimeDegreeTrees.Forms

namespace PrimeDegreeTrees

/-- In the full three-branch family, the radicand is `-pabc`. At these
two primes no ordered triple of distinct positive valencies makes `abc`
a square. This is a finite obstruction to the given family only. -/
private def lowerBound (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => if (m+1)^2 ≤ n then m+1 else lowerBound n m

private def noSquareTest (p : ℕ) : Prop :=
  ∀ a b : Fin (p+1), 0 < (a:ℕ) → (a:ℕ) < b → (b:ℕ) < p-a-b →
    let n := (a:ℕ)*b*(p-a-b)
    let r := lowerBound n (2*p)
    r^2 < n ∧ n < (r+1)^2

private instance (p : ℕ) : Decidable (noSquareTest p) := by
  unfold noSquareTest
  infer_instance

private theorem fromTest {p : ℕ} (ht : noSquareTest p) {a b c k : ℕ}
    (h₀ : 0 < a) (hab : a < b) (hbc : b < c) (hs : a+b+c=p) :
    a*b*c ≠ k^2 := by
  intro hk
  let fa : Fin (p+1) := ⟨a,by omega⟩
  let fb : Fin (p+1) := ⟨b,by omega⟩
  have hc : p-a-b=c := by omega
  have h := ht fa fb h₀ hab (by change b < p-a-b; omega)
  dsimp only [fa,fb] at h
  rw [hc,hk] at h
  let r := lowerBound (k^2) (2*p)
  change r^2 < k^2 ∧ k^2 < (r+1)^2 at h
  rcases le_or_gt k r with hl|hl
  · exact h.1.not_ge (Nat.pow_le_pow_left hl 2)
  · exact h.2.not_ge (Nat.pow_le_pow_left (by omega : r+1 ≤ k) 2)

private theorem test13 : noSquareTest 13 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem test37 : noSquareTest 37 := by decide

theorem noSquarePassport {p a b c k : ℕ} (hp : p=13 ∨ p=37)
    (h₀ : 0<a) (hab : a<b) (hbc : b<c) (hdeg : a+b+c=p) :
    a*b*c ≠ k^2 := by
  rcases hp with rfl|rfl
  · exact fromTest test13 h₀ hab hbc hdeg
  · exact fromTest test37 h₀ hab hbc hdeg

/-- The order conditions and pairwise products all survive the substitutions. -/
theorem passport_of_triple {p : ℕ} (t : Triple p) :
    0 < t.u*t.v ∧ t.u*t.v < t.u*t.w ∧ t.u*t.w < t.v*t.w ∧
    (t.u*t.v)*(t.u*t.w)*(t.v*t.w) = (t.u*t.v*t.w)^2 := by
  have hu := t.pos; have hv := t.uv; have hw := t.vw
  exact ⟨Nat.mul_pos hu (by omega), Nat.mul_lt_mul_of_pos_left hw hu,
    Nat.mul_lt_mul_of_pos_right hv (by omega), by ring⟩

theorem noTriple {p : ℕ} (hp : p=13 ∨ p=37) : IsEmpty (Triple p) := by
  constructor
  intro t
  obtain ⟨h₀,hab,hbc,hs⟩ := passport_of_triple t
  exact noSquarePassport hp h₀ hab hbc t.degree hs

end PrimeDegreeTrees
