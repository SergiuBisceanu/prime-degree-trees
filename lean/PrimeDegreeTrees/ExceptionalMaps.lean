import Mathlib

/-! For the exceptional maps we verify the normalized pole parameter, the
constant numerator of the logarithmic derivative, and noncollision of the
five finite points in characteristic zero. -/

namespace PrimeDegreeTrees.ExceptionalMaps

noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def h (k b t : F) := b*(1-t)/k
def i (k b t : F) := b*(1-t)*(b*(1-t)-k*(1+t))/(2*k^2)

def q (k b t x : F) := x^2-h k b t*x+i k b t

def logNumerator (k b t x : F) :=
  2*k*(x-1)*(x-t)*q k b t x + b*x*(x-t)*q k b t x
    - b*x*(x-1)*q k b t x - k*x*(x-1)*(x-t)*(2*x-h k b t)

def poleEquation (k b t : F) :=
  (b+k)*(b+2*k)*t^2+2*(k^2-b^2)*t+(b-k)*(b-2*k)

theorem constantLogNumerator (k b t x : F) (hk : k ≠ 0)
    (ht : poleEquation k b t = 0) :
    logNumerator k b t x = 2*k*t*i k b t := by
  unfold logNumerator q h i
  unfold poleEquation at ht
  field_simp
  linear_combination (norm := ring_nf) b * (1-t) * x * ht

private theorem pole13 (s : F) (hs : s^2 = -13) :
    poleEquation 8 5 ((-13+8*s)/91) = 0 := by
  unfold poleEquation
  linear_combination (norm := ring_nf) (192/91 : F)*hs

private theorem pole37 (s : F) (hs : s^2 = -37) :
    poleEquation 20 17 ((-37+20*s)/703) = 0 := by
  unfold poleEquation
  linear_combination (norm := ring_nf) (1200/703 : F)*hs

omit [CharZero F] in
private theorem quadraticAvoids {s a b d : F} (hs : s^2 = -d)
    (hn : a^2+d*b^2 ≠ 0) : a+b*s ≠ 0 := by
  intro hzero
  apply hn
  linear_combination (a-b*s)*hzero + b^2*hs

def Witness (k b t : F) : Prop :=
  t ≠ 0 ∧ t ≠ 1 ∧ 2*k*t*i k b t ≠ 0 ∧
  (∀ x, logNumerator k b t x = 2*k*t*i k b t)

private theorem witness {k b t : F} (hk : k ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0)
    (hu : 1-t ≠ 0) (hv : b*(1-t)-k*(1+t) ≠ 0) (he : poleEquation k b t = 0) :
    Witness k b t := by
  refine ⟨ht, fun hh => hu (by rw [hh]; ring), ?_, fun x => constantLogNumerator k b t x hk he⟩
  unfold i
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk) ht)
    (div_ne_zero (mul_ne_zero (mul_ne_zero hb hu) hv) (mul_ne_zero (by norm_num) (pow_ne_zero _ hk)))

theorem witness13 (s : F) (hs : s^2 = -13) : Witness 8 5 ((-13+8*s)/91) := by
  apply witness (by norm_num) (by norm_num) _ _ _ (pole13 s hs)
  · apply div_ne_zero _ (by norm_num)
    exact quadraticAvoids hs (by norm_num)
  · convert quadraticAvoids (a:=8/7) (b:=-8/91) hs (by norm_num) using 1; ring
  · convert quadraticAvoids (a:=-8/7) (b:=-8/7) hs (by norm_num) using 1; ring

theorem witness37 (s : F) (hs : s^2 = -37) : Witness 20 17 ((-37+20*s)/703) := by
  apply witness (by norm_num) (by norm_num) _ _ _ (pole37 s hs)
  · apply div_ne_zero _ (by norm_num)
    exact quadraticAvoids hs (by norm_num)
  · convert quadraticAvoids (a:=20/19) (b:=-20/703) hs (by norm_num) using 1; ring
  · convert quadraticAvoids (a:=-20/19) (b:=-20/19) hs (by norm_num) using 1; ring

omit [CharZero F] in
/-- A common zero of Q and its derivative makes the cleared numerator zero. -/
theorem simpleRoots {k b t : F} (hw : Witness k b t) {x : F}
    (hx : q k b t x = 0) : 2*x-h k b t ≠ 0 := by
  intro h'
  apply hw.2.2.1
  rw [← hw.2.2.2 x]
  simp [logNumerator,hx,h']

omit [CharZero F] in
theorem separateRoots {k b t : F} (hw : Witness k b t) :
    q k b t 0 ≠ 0 ∧ q k b t 1 ≠ 0 ∧ q k b t t ≠ 0 := by
  constructor
  · intro h'
    apply hw.2.2.1
    rw [← hw.2.2.2 0]
    simp [logNumerator,h']
  constructor
  · intro h'
    apply hw.2.2.1
    rw [← hw.2.2.2 1]
    simp [logNumerator,h']
  · intro h'
    apply hw.2.2.1
    rw [← hw.2.2.2 t]
    simp [logNumerator,h']

private theorem radical_not_rat {m : ℕ} (hm : 0 < m) (s : F) (hs : s^2= -(m:F))
    (q : ℚ) : s ≠ (q:F) := by
  intro he
  have H : ((q^2+(m:ℚ):ℚ):F)=0 := by
    push_cast; rw [← he]; exact eq_neg_iff_add_eq_zero.mp hs
  have hq : q^2+(m:ℚ)=0 := by exact_mod_cast H
  have hp : (0:ℚ) < m := by exact_mod_cast hm
  nlinarith [sq_nonneg q]

/-- The noncollision and logarithmic-derivative certificate works uniformly.
For odd m the two displayed half-integers are the integer multiplicities of
the rational Belyi map. -/
theorem witness_all (m : ℕ) (hm : 5 ≤ m) (s : F) (hs : s^2= -(m:F)) :
    Witness (((m:F)+3)/2) (((m:F)-3)/2)
      (2*(-(m:F)+(((m:F)+3)/2)*s)/((m:F)*(m+1))) := by
  let M : ℚ := m
  let K := (M+3)/2
  let B := (M-3)/2
  let t : F := 2*(-(M:F)+(K:F)*s)/((M:F)*(M+1))
  have hmQ : (5:ℚ)≤M := by dsimp [M]; exact_mod_cast hm
  have km : K ≠ 0 := by dsimp [K]; linarith
  have bm : B ≠ 0 := by dsimp [B]; linarith
  have nz : (M:F)≠0 := by exact_mod_cast (show M≠0 by linarith)
  have plus : (M:F)+1≠0 := by exact_mod_cast (show M+1≠0 by linarith)
  have dk : (K:F)≠0 := by exact_mod_cast km
  have db : (B:F)≠0 := by exact_mod_cast bm
  have d := mul_ne_zero nz plus
  have avoid (q : ℚ) : t≠(q:F) := by
    intro he
    apply radical_not_rat (by omega : 0 < m) s hs ((q*(M*(M+1))+2*M)/(2*K))
    push_cast
    rw [eq_div_iff (mul_ne_zero (by norm_num) dk)]
    have e := (div_eq_iff d).mp he
    linear_combination e
  have one : 1-t≠0 := fun h => (by simpa using avoid 1 : t≠1) (sub_eq_zero.mp h).symm
  have other : (B:F)*(1-t)-(K:F)*(1+t) ≠ 0 := by
    intro he
    apply avoid ((B-K)/(B+K))
    have sum : (B:F)+K≠0 := by
      exact_mod_cast (show B+K≠0 by dsimp [B,K]; linarith)
    push_cast
    rw [eq_div_iff sum]
    linear_combination -he
  have E : (M:F)*(M+1)*t + 2*M = ((M:F)+3)*s := by
    dsimp [t,K]
    push_cast
    field_simp [nz,plus]
    ring
  have pole : poleEquation (K:F) B t=0 := by
    have H : ((2/3:F)*M*(M+1))*poleEquation (K:F) B t=0 := by
      calc
        _ = ((M:F)*(M+1)*t+2*M)^2+(M:F)*(M+3)^2 := by
          unfold poleEquation; dsimp [K,B]; push_cast; ring
        _ = 0 := by rw [E,mul_pow,hs]; dsimp [M]; push_cast; ring
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) nz) plus)
  have W := witness dk db (by simpa using avoid 0) one other pole
  simpa [t,M,B,K] using W

open Polynomial

def poleQuadratic (k b : ℕ) (t : F) : F[X] :=
  X^2-C (h (k:F) b t)*X+C (i (k:F) b t)

def poleDen (k b : ℕ) (t : F) : F[X] :=
  (X-C t)^b * (poleQuadratic k b t)^k

/-- The normalized rational function, as an element of the fraction field
of the polynomial ring. -/
def normalizedMap (k b : ℕ) (t : F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (X^(2*k)*(X-C 1)^b) /
    algebraMap F[X] (RatFunc F) (poleDen k b t)

omit [CharZero F] in
theorem quadratic_ne_zero (k b : ℕ) (t : F) : poleQuadratic k b t≠0 := by
  intro he
  have H := congrArg (fun f : F[X] => f.coeff 2) he
  simp [poleQuadratic,coeff_X_pow] at H

omit [CharZero F] in
theorem mult_pow (f : F[X]) (hf : f≠0) (t : F) (k : ℕ) :
    rootMultiplicity t (f^k)=k*rootMultiplicity t f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf),ih,Nat.succ_mul]

omit [CharZero F] in
theorem pole_order_recovers {k b : ℕ} (hb : 0<b) (hk : b<k) (t r : F)
    (ht : Witness (k:F) b t)
    (H : rootMultiplicity t (poleDen k b t)=rootMultiplicity t (poleDen k b r)) : t=r := by
  classical
  have nz (r : F) : poleDen k b r ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (quadratic_ne_zero _ _ _))
  have notRoot : ¬ (poleQuadratic k b t).IsRoot t := by
    simpa [IsRoot,poleQuadratic,q] using (separateRoots ht).2.2
  by_contra hn
  simp only [poleDen,rootMultiplicity_mul (nz t),rootMultiplicity_mul (nz r),
    mult_pow _ (quadratic_ne_zero _ _ _),
    mult_pow _ (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C,if_neg hn,
    rootMultiplicity_eq_zero notRoot,mul_zero,add_zero,zero_add] at H
  simp at H
  generalize rootMultiplicity t (poleQuadratic k b r) = n at H
  cases n with
  | zero => simp_all
  | succ n => rw [Nat.mul_succ] at H; omega

omit [CharZero F] in
/-- The distinguished pole recovers t from the normalized rational function,
also when b=1. All other poles have multiplicity divisible by k. -/
theorem parameter_recovery {k b : ℕ} (hb : 0<b) (hk : b<k) (t r : F)
    (ht : Witness (k:F) b t) (he : normalizedMap k b t=normalizedMap k b r) : t=r := by
  classical
  have inj := RatFunc.algebraMap_injective F
  have N : (X:F[X])^(2*k)*(X-C 1)^b ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _))
  have N' : algebraMap F[X] (RatFunc F) (X^(2*k)*(X-C 1)^b) ≠ 0 := by
    intro hz; exact N (inj (by simpa using hz))
  simp only [normalizedMap,div_eq_mul_inv,mul_right_inj' N',inv_inj] at he
  have hd : poleDen k b t=poleDen k b r := inj he
  exact pole_order_recovers hb hk t r ht (congrArg (rootMultiplicity t) hd)

end

end PrimeDegreeTrees.ExceptionalMaps
