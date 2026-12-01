import Mathlib

/-! A positive definite reduced form of discriminant `-4p` has the form
`[A, ±2b, C]`. The Boolean records a negative middle coefficient.
We count all reduced forms, including the imprimitive ones. -/

namespace PrimeDegreeTrees

@[ext] structure Triple (p : ℕ) where
  u : ℕ
  v : ℕ
  w : ℕ
  pos : 0 < u
  uv : u < v
  vw : v < w
  degree : u*v + u*w + v*w = p

@[ext] structure Reduced (p : ℕ) where
  A : ℕ
  b : ℕ
  C : ℕ
  negative : Bool
  pos : 0 < A
  left : 2*b ≤ A
  right : A ≤ C
  det : A*C = p + b*b
  sign : negative = true → 0 < b ∧ 2*b < A ∧ A < C

def Reduced.Interior {p : ℕ} (f : Reduced p) : Prop :=
  0 < f.b ∧ 2*f.b < f.A ∧ f.A < f.C

/-- The mutually inverse substitutions in the paper. -/
def tripleToForm {p : ℕ} (t : Triple p) (negative : Bool) : Reduced p where
  A := t.u + t.v
  b := t.u
  C := t.u + t.w
  negative := negative
  pos := by have := t.pos; omega
  left := by have := t.uv; omega
  right := by have := t.vw; omega
  det := by nlinarith only [t.degree]
  sign := by have := t.pos; have := t.uv; have := t.vw; omega

def formToTriple {p : ℕ} (f : Reduced p) (h : f.Interior) : Triple p where
  u := f.b
  v := f.A - f.b
  w := f.C - f.b
  pos := h.1
  uv := by obtain ⟨_, hb, _⟩ := h; omega
  vw := by obtain ⟨_, hb, hc⟩ := h; omega
  degree := by
    obtain ⟨_, hb, hc⟩ := h
    have hu : f.A - f.b + f.b = f.A := Nat.sub_add_cancel (by omega)
    have hv : f.C - f.b + f.b = f.C := Nat.sub_add_cancel (by omega)
    have hd := f.det
    -- Replace A and C only in the determinant equation.
    rw [← hu, ← hv] at hd
    nlinarith only [hd]

theorem triple_form_interior {p} (t : Triple p) (s : Bool) : (tripleToForm t s).Interior := by
  change 0 < t.u ∧ 2*t.u < t.u+t.v ∧ t.u+t.v < t.u+t.w
  have := t.pos; have := t.uv; have := t.vw; omega

theorem triple_roundtrip {p} (t : Triple p) (s : Bool) :
    formToTriple (tripleToForm t s) (triple_form_interior t s) = t := by
  apply Triple.ext <;> simp [formToTriple, tripleToForm]

theorem form_roundtrip {p} (f : Reduced p) (h : f.Interior) :
    tripleToForm (formToTriple f h) f.negative = f := by
  obtain ⟨hb, ha, hc⟩ := h
  apply Reduced.ext <;> simp [formToTriple, tripleToForm] <;> omega

/-- The unrestricted bijection, before any use of primality. -/
def interiorEquiv (p : ℕ) : (Triple p × Bool) ≃ { f : Reduced p // f.Interior } where
  toFun t := ⟨tripleToForm t.1 t.2, triple_form_interior t.1 t.2⟩
  invFun f := (formToTriple f.1 f.2, f.1.negative)
  left_inv t := by rcases t with ⟨t,s⟩; exact Prod.ext (triple_roundtrip t s) rfl
  right_inv f := by apply Subtype.ext; exact form_roundtrip f.1 f.2

private theorem ordered_factors {p x y : ℕ} (hp : p.Prime) (hxy : x*y=p) (hle : x ≤ y) :
    x = 1 ∧ y = p := by
  rcases hp.eq_one_or_self_of_dvd x ⟨y,hxy.symm⟩ with hx | hx
  · subst x; simpa using hxy
  · subst x
    have hy : y = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa using hxy
    have := hp.two_le
    omega

private def principalForm (p : ℕ) (h : 3 < p) : Reduced p where
  A := 1
  b := 0
  C := p
  negative := false
  pos := by decide
  left := by decide
  right := by omega
  det := by simp
  sign := by simp

private def evenForm (p : ℕ) (hp : p.Prime) (h : 3 < p) : Reduced p where
  A := 2
  b := 1
  C := (p+1)/2
  negative := false
  pos := by decide
  left := by decide
  right := by omega
  det := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); omega
  sign := by simp

private theorem boundary {p} (hp : p.Prime) (h : 3 < p) (f : Reduced p)
    (hf : ¬ f.Interior) : f = principalForm p h ∨ f = evenForm p hp h := by
  have ha := f.left
  have hc := f.right
  have hd := f.det
  have hn : f.negative = false := by cases hs : f.negative <;> simp_all [Reduced.Interior, f.sign]
  by_cases hb : f.b = 0
  · have hh := ordered_factors hp (x := f.A) (y := f.C) (by simpa [hb] using hd) hc
    left; apply Reduced.ext <;> simp [principalForm, hh.1, hh.2, hn, hb]
  by_cases hab : f.A = 2*f.b
  · have he : 2*f.C-f.b+f.b=2*f.C := Nat.sub_add_cancel (by omega)
    have hfprod : f.b * (2*f.C-f.b) = p := by
      change f.A * f.C = p + f.b * f.b at hd
      rw [hab] at hd
      nlinarith only [congrArg (fun z => f.b * z) he,hd]
    obtain ⟨hb', hc'⟩ := ordered_factors hp hfprod (by omega)
    right; apply Reduced.ext <;> simp [evenForm, hn] <;> omega
  · have heq : f.A=f.C := by unfold Reduced.Interior at hf; omega
    have hsub : f.A-f.b+f.b=f.A := Nat.sub_add_cancel (by omega)
    have hprod : (f.A-f.b)*(f.A+f.b)=p := by
      rw [← heq, ← hsub] at hd
      nth_rw 2 [← hsub]
      nlinarith only [hd]
    obtain ⟨_,_⟩ := ordered_factors hp hprod (by omega)
    omega

/-- Two boundary forms and two choices of sign for each triple. -/
noncomputable def reducedEquiv {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    (Bool ⊕ (Triple p × Bool)) ≃ Reduced p := by
  let encode : Bool ⊕ (Triple p × Bool) → Reduced p :=
    Sum.elim (fun s => if s then evenForm p hp h else principalForm p h)
      (fun t => tripleToForm t.1 t.2)
  apply Equiv.ofBijective encode
  constructor
  · intro x y heq
    cases x with
    | inl s =>
      cases y with
      | inl r => cases s <;> cases r <;> simp_all [encode, principalForm, evenForm]
      | inr t =>
        have hi := triple_form_interior t.1 t.2
        cases s <;> simp [encode] at heq <;> rw [← heq] at hi <;>
          simp [Reduced.Interior, principalForm, evenForm] at hi
    | inr t =>
      cases y with
      | inl s =>
        have hi := triple_form_interior t.1 t.2
        cases s <;> simp [encode] at heq <;> rw [heq] at hi <;>
          simp [Reduced.Interior, principalForm, evenForm] at hi
      | inr r =>
        apply congrArg Sum.inr
        apply (interiorEquiv p).injective
        apply Subtype.ext
        exact heq
  · intro f
    by_cases hi : f.Interior
    · exact ⟨.inr (formToTriple f hi,f.negative), form_roundtrip f hi⟩
    · rcases boundary hp h f hi with hf|hf
      · exact ⟨.inl false,hf.symm⟩
      · exact ⟨.inl true,hf.symm⟩

instance (p : ℕ) : Finite (Triple p) := by
  have bounds (t : Triple p) : t.u ≤ p ∧ t.v ≤ p ∧ t.w ≤ p := by
    have hu := t.pos; have hv := t.uv; have hw := t.vw
    have hmul := Nat.mul_le_mul_right t.w (show 1 ≤ t.v by omega)
    simp only [one_mul] at hmul
    have hd := t.degree
    omega
  let pack (t : Triple p) : Fin (p+1) × Fin (p+1) × Fin (p+1) :=
    (⟨t.u,by have := (bounds t).1; omega⟩,⟨t.v,by have := (bounds t).2.1; omega⟩,
      ⟨t.w,by have := (bounds t).2.2; omega⟩)
  apply Finite.of_injective pack
  intro t r heq
  have := congrArg (fun a => (a.1 : ℕ)) heq
  have := congrArg (fun a => (a.2.1 : ℕ)) heq
  have := congrArg (fun a => (a.2.2 : ℕ)) heq
  apply Triple.ext <;> assumption

theorem reduced_count {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    Nat.card (Reduced p) = 2 + 2 * Nat.card (Triple p) := by
  rw [← Nat.card_congr (reducedEquiv hp h), Nat.card_sum, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

end PrimeDegreeTrees
