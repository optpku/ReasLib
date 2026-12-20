/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Algebra.Polynomial.IntCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Powers of a quadratic with integer polynomial coefficients

Ascending lists of integer coefficient lists represent bivariate polynomials.
Repeated multiplication by a fixed quadratic computes its power while retaining
the padding of the coefficient lists.
-/

@[expose] public section

namespace Polynomial.Int

variable {R : Type*} [CommRing R]

/-- Evaluate the coefficients at `α` and the resulting row at `t`, both by Horner's rule. -/
def evalRow : List (List ℤ) → R → R → R
  | [], _, _ => 0
  | p :: r, α, t => horner α p + t * evalRow r α t

/-- Add two rows coefficientwise with zero padding, retaining the longer row's tail. -/
def addRows : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], s => s
  | p :: r, [] => p :: r
  | p :: r, q :: s => add p q :: addRows r s

/-- Multiply each coefficient of a row by a fixed integer polynomial, retaining padding. -/
def scaleRow (g : List ℤ) (r : List (List ℤ)) : List (List ℤ) := r.map (multiplyPadded g)

/-- Evaluation of the empty row is zero. -/
@[simp] lemma evalRow_nil (α t : R) : evalRow [] α t = 0 := rfl

/-- Evaluation adds the value of the head coefficient to `t` times the tail evaluation. -/
@[simp] lemma evalRow_cons (p : List ℤ) (r : List (List ℤ)) (α t : R) :
    evalRow (p :: r) α t = horner α p + t * evalRow r α t := rfl

/-- Evaluation preserves zero-padded row addition. -/
lemma evalRow_addRows (r s : List (List ℤ)) (α t : R) :
    evalRow (addRows r s) α t = evalRow r α t + evalRow s α t := by
  induction r generalizing s with
  | nil => simp [addRows]
  | cons p r ih =>
    cases s with
    | nil => simp [addRows]
    | cons q s =>
      simp only [addRows, evalRow_cons, horner_add, ih]
      ring

/-- Evaluation of a scaled row multiplies its value by the value of the scaling polynomial. -/
lemma evalRow_scaleRow (g : List ℤ) (r : List (List ℤ)) (α t : R) :
    evalRow (scaleRow g r) α t = horner α g * evalRow r α t := by
  induction r with
  | nil => simp [scaleRow]
  | cons p r ih =>
    simp only [scaleRow, List.map_cons, evalRow_cons, horner_multiplyPadded] at *
    rw [ih]
    ring

/-- Prepending an empty coefficient shifts the row by one degree, multiplying its value by `t`. -/
lemma evalRow_shift (r : List (List ℤ)) (α t : R) :
    evalRow (([] : List ℤ) :: r) α t = t * evalRow r α t := by
  simp

/-- One step of the quadratic recurrence multiplies a row by `g₀ + g₁ t + g₂ t²`. -/
def quadraticStep (g₀ g₁ g₂ : List ℤ) (r : List (List ℤ)) : List (List ℤ) :=
  addRows (scaleRow g₀ r) (addRows ([] :: scaleRow g₁ r) ([] :: [] :: scaleRow g₂ r))

/-- The coefficients in `t` of `(g₀ + g₁ t + g₂ t²) ^ k`, with each coefficient
itself an ascending list of integer coefficients. -/
def quadraticPower (g₀ g₁ g₂ : List ℤ) : ℕ → List (List ℤ)
  | 0 => [[1]]
  | k + 1 => quadraticStep g₀ g₁ g₂ (quadraticPower g₀ g₁ g₂ k)

/-- Evaluating the recursively computed row gives the corresponding power of the evaluated quadratic. -/
lemma evalRow_quadraticPower (g₀ g₁ g₂ : List ℤ) (k : ℕ) (α t : R) :
    evalRow (quadraticPower g₀ g₁ g₂ k) α t =
      (horner α g₀ + horner α g₁ * t + horner α g₂ * t ^ 2) ^ k := by
  induction k with
  | zero => simp [quadraticPower]
  | succ k ih =>
    simp only [quadraticPower, quadraticStep, evalRow_addRows, evalRow_scaleRow, evalRow_shift,
      ih, pow_succ]
    ring

/-- The row with each coefficient polynomial packed at the base `β`. -/
def encodeRow (r : List (List ℤ)) (β : ℤ) : List ℤ := r.map (fun p => encoded β p)

/-- Encoding the empty row gives the empty list. -/
@[simp] lemma encodeRow_nil (β : ℤ) : encodeRow [] β = [] := rfl

/-- Encoding a row encodes its head polynomial and then its tail. -/
@[simp] lemma encodeRow_cons (p : List ℤ) (r : List (List ℤ)) (β : ℤ) :
    encodeRow (p :: r) β = encoded β p :: encodeRow r β := rfl

/-- Encoding a row preserves its outer length. -/
@[simp] lemma length_encodeRow (r : List (List ℤ)) (β : ℤ) : (encodeRow r β).length = r.length := by
  simp [encodeRow]

/-- Casting the two-base encoding of a row into a commutative ring gives the
row's evaluation at the corresponding integer points. -/
lemma cast_encodedRow (r : List (List ℤ)) (β τ : ℤ) :
    (encoded τ (encodeRow r β) : R) = evalRow r (β : R) (τ : R) := by
  induction r with
  | nil => simp
  | cons p r ih =>
    simp only [encodeRow_cons, encoded_cons, _root_.Int.cast_add, _root_.Int.cast_mul,
      cast_encoded β p, ih, evalRow_cons]

/-- Encoding the coefficients at `β` and the outer row at `τ` gives the
`k`-th power of the single encoded quadratic. Both bases may be arbitrary integers. -/
theorem encoded_quadraticPower (g₀ g₁ g₂ : List ℤ) (k : ℕ) (β τ : ℤ) :
    encoded τ (encodeRow (quadraticPower g₀ g₁ g₂ k) β)
      = (encoded β g₀ + encoded β g₁ * τ + encoded β g₂ * τ ^ 2) ^ k := by
  have h := evalRow_quadraticPower g₀ g₁ g₂ k (β : ℝ) (τ : ℝ)
  rw [← cast_encodedRow (quadraticPower g₀ g₁ g₂ k) β τ,
    ← cast_encoded β g₀, ← cast_encoded β g₁, ← cast_encoded β g₂] at h
  exact_mod_cast h

/-- The `L¹` norm of a row: the total of its coefficients' absolute values. -/
def rowL1 : List (List ℤ) → ℤ
  | [] => 0
  | p :: r => l1 p + rowL1 r

/-- The empty row has coefficient norm zero. -/
@[simp] lemma rowL1_nil : rowL1 [] = 0 := rfl

/-- The row norm is the norm of its head polynomial plus the norm of the tail. -/
@[simp] lemma rowL1_cons (p : List ℤ) (r : List (List ℤ)) :
    rowL1 (p :: r) = l1 p + rowL1 r := rfl

/-- The total coefficient norm of a row is nonnegative. -/
lemma rowL1_nonneg (r : List (List ℤ)) : 0 ≤ rowL1 r := by
  induction r with
  | nil => simp
  | cons p r ih => have := l1_nonneg p; simp only [rowL1_cons]; omega

/-- Zero-padded row addition satisfies the triangle inequality for the total coefficient norm. -/
lemma rowL1_addRows_le (r s : List (List ℤ)) : rowL1 (addRows r s) ≤ rowL1 r + rowL1 s := by
  induction r generalizing s with
  | nil => simp [addRows]
  | cons p r ih =>
    cases s with
    | nil => simp [addRows]
    | cons q s =>
      have h1 := ih s
      have h2 := l1_add_le p q
      simp only [addRows, rowL1_cons]
      omega

/-- Multiplying every row entry by a polynomial bounds the row norm by the product of norms. -/
lemma rowL1_scaleRow_le (g : List ℤ) (r : List (List ℤ)) :
    rowL1 (scaleRow g r) ≤ l1 g * rowL1 r := by
  induction r with
  | nil => simp [scaleRow]
  | cons p r ih =>
    simp only [scaleRow, List.map_cons, rowL1_cons] at ih ⊢
    rw [mul_add]
    exact add_le_add (l1_multiplyPadded_le g p) ih

private lemma rowL1_quadraticStep_le (g₀ g₁ g₂ : List ℤ) (r : List (List ℤ)) :
    rowL1 (quadraticStep g₀ g₁ g₂ r) ≤ (l1 g₀ + l1 g₁ + l1 g₂) * rowL1 r := by
  have h0 := rowL1_scaleRow_le g₀ r
  have h1 := rowL1_scaleRow_le g₁ r
  have h2 := rowL1_scaleRow_le g₂ r
  have e1 := rowL1_addRows_le (scaleRow g₀ r) (addRows ([] :: scaleRow g₁ r) ([] :: [] :: scaleRow g₂ r))
  have e2 := rowL1_addRows_le ([] :: scaleRow g₁ r) ([] :: [] :: scaleRow g₂ r)
  simp only [quadraticStep, rowL1_cons, l1_nil] at *
  nlinarith [e1, e2, h0, h1, h2]

/-- The total coefficient norm of a quadratic power row is at most the `k`-th power
of the sum of the three multiplier norms. -/
theorem rowL1_quadraticPower_le (g₀ g₁ g₂ : List ℤ) (k : ℕ) :
    rowL1 (quadraticPower g₀ g₁ g₂ k) ≤ (l1 g₀ + l1 g₁ + l1 g₂) ^ k := by
  induction k with
  | zero => simp [quadraticPower]
  | succ k ih =>
    have hg : 0 ≤ l1 g₀ + l1 g₁ + l1 g₂ := by
      have := l1_nonneg g₀; have := l1_nonneg g₁; have := l1_nonneg g₂; omega
    calc rowL1 (quadraticPower g₀ g₁ g₂ (k + 1))
        ≤ (l1 g₀ + l1 g₁ + l1 g₂) * rowL1 (quadraticPower g₀ g₁ g₂ k) := rowL1_quadraticStep_le _ _ _ _
      _ ≤ (l1 g₀ + l1 g₁ + l1 g₂) * (l1 g₀ + l1 g₁ + l1 g₂) ^ k := by
          exact mul_le_mul_of_nonneg_left ih hg
      _ = (l1 g₀ + l1 g₁ + l1 g₂) ^ (k + 1) := by ring

/-- Zero-padded row addition has the outer length of the longer input. -/
lemma length_addRows (r s : List (List ℤ)) :
    (addRows r s).length = max r.length s.length := by
  induction r generalizing s with
  | nil => simp [addRows]
  | cons p r ih =>
    cases s with
    | nil => simp [addRows]
    | cons q s => simp [addRows, ih]

/-- Multiplying the coefficient polynomials by a fixed polynomial preserves outer row length. -/
@[simp] lemma length_scaleRow (g : List ℤ) (r : List (List ℤ)) :
    (scaleRow g r).length = r.length := by
  simp [scaleRow]

/-- The row of the `k`-th power has `2k+1` entries, whatever the multiplier. -/
@[simp] lemma length_quadraticPower (g₀ g₁ g₂ : List ℤ) (k : ℕ) :
    (quadraticPower g₀ g₁ g₂ k).length = 2 * k + 1 := by
  induction k with
  | zero => simp [quadraticPower]
  | succ k ih =>
    simp only [quadraticPower, quadraticStep, length_addRows, length_scaleRow, List.length_cons, ih]
    omega

/-- Zero-padded row addition preserves any uniform bound on the lengths of the input entries. -/
lemma mem_addRows_length_le {m : ℕ} : ∀ (r s : List (List ℤ)),
    (∀ p ∈ r, p.length ≤ m) → (∀ q ∈ s, q.length ≤ m) →
    ∀ x ∈ addRows r s, x.length ≤ m := by
  intro r
  induction r with
  | nil => intro s _ hs x hx; exact hs x (by simpa [addRows] using hx)
  | cons p r ih =>
    intro s hr hs x hx
    cases s with
    | nil => exact hr x (by simpa [addRows] using hx)
    | cons q s =>
      change x ∈ add p q :: addRows r s at hx
      rcases List.mem_cons.1 hx with h | h
      · subst h
        have := hr p (List.mem_cons_self ..)
        have := hs q (List.mem_cons_self ..)
        rw [length_add]
        omega
      · exact ih s (fun y hy => hr y (List.mem_cons_of_mem _ hy))
          (fun y hy => hs y (List.mem_cons_of_mem _ hy)) x h

/-- Multiplying each entry of a row by `g` increases a uniform entry-length bound
by at most `g.length`. -/
lemma mem_scaleRow_length_le {m : ℕ} (g : List ℤ) (r : List (List ℤ))
    (hr : ∀ p ∈ r, p.length ≤ m) : ∀ x ∈ scaleRow g r, x.length ≤ g.length + m := by
  intro x hx
  simp only [scaleRow, List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have := length_multiplyPadded_le g p
  have := hr p hp
  omega

/-- Each entry of the `k`-th row has length at most `1 + G*k`, where `G` bounds the lengths
of the multipliers. -/
theorem qrow_entry_length_le (g₀ g₁ g₂ : List ℤ) (G : ℕ)
    (h0 : g₀.length ≤ G) (h1 : g₁.length ≤ G) (h2 : g₂.length ≤ G) :
    ∀ (k : ℕ), ∀ p ∈ quadraticPower g₀ g₁ g₂ k, p.length ≤ 1 + G * k := by
  intro k
  induction k with
  | zero =>
    intro p hp
    simp only [quadraticPower, List.mem_singleton] at hp
    subst hp
    simp
  | succ k ih =>
    intro p hp
    have hGk : G * (k + 1) = G * k + G := by ring
    have hb : ∀ q ∈ quadraticPower g₀ g₁ g₂ k, q.length ≤ 1 + G * k := ih
    have e0 : ∀ x ∈ scaleRow g₀ (quadraticPower g₀ g₁ g₂ k), x.length ≤ 1 + G * (k + 1) := by
      intro x hx; have := mem_scaleRow_length_le g₀ _ hb x hx; omega
    have e1 : ∀ x ∈ ([] : List ℤ) :: scaleRow g₁ (quadraticPower g₀ g₁ g₂ k),
        x.length ≤ 1 + G * (k + 1) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; simp
      · have := mem_scaleRow_length_le g₁ _ hb x h; omega
    have e2 : ∀ x ∈ ([] : List ℤ) :: ([] : List ℤ) :: scaleRow g₂ (quadraticPower g₀ g₁ g₂ k),
        x.length ≤ 1 + G * (k + 1) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; simp
      rcases List.mem_cons.1 h with h' | h'
      · subst h'; simp
      · have := mem_scaleRow_length_le g₂ _ hb x h'; omega
    exact mem_addRows_length_le _ _ e0 (mem_addRows_length_le _ _ e1 e2) p hp

/-- The coefficient norm of an entry is at most the total coefficient norm of the row. -/
lemma l1_le_rowL1 : ∀ (r : List (List ℤ)) (p : List ℤ), p ∈ r → l1 p ≤ rowL1 r := by
  intro r
  induction r with
  | nil => intro p hp; cases hp
  | cons q r ih =>
    intro p hp
    rcases List.mem_cons.1 hp with h | h
    · subst h; have := rowL1_nonneg r; simp only [rowL1_cons]; omega
    · have := ih p h; have := l1_nonneg q; simp only [rowL1_cons]; omega

/-- Every coefficient of every entry of a row is bounded by the row's `L¹` norm. -/
lemma abs_le_rowL1 (r : List (List ℤ)) (p : List ℤ) (hp : p ∈ r)
    (a : ℤ) (ha : a ∈ p) : |a| ≤ rowL1 r :=
  (abs_le_l1 p a ha).trans (l1_le_rowL1 r p hp)

/-- When `β ≥ 1` and the multiplier lengths are at most `G`, the row norm bound
times `β ^ (1 + G * k)` bounds every inner encoding. An outer base `τ` strictly
greater than twice this bound makes each encoding a balanced digit. -/
theorem rowZ_bound (g₀ g₁ g₂ : List ℤ) (k G : ℕ) (β τ : ℤ) (hβ : 1 ≤ β)
    (h0 : g₀.length ≤ G) (h1 : g₁.length ≤ G) (h2 : g₂.length ≤ G)
    (hτ : 2 * ((l1 g₀ + l1 g₁ + l1 g₂) ^ k * β ^ (1 + G * k)) < τ) :
    ∀ a ∈ encodeRow (quadraticPower g₀ g₁ g₂ k) β, 2 * |a| < τ := by
  intro a ha
  simp only [encodeRow, List.mem_map] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  have hlen : p.length ≤ 1 + G * k := qrow_entry_length_le g₀ g₁ g₂ G h0 h1 h2 k p hp
  have hl1p : l1 p ≤ (l1 g₀ + l1 g₁ + l1 g₂) ^ k :=
    le_trans (l1_le_rowL1 _ p hp) (rowL1_quadraticPower_le g₀ g₁ g₂ k)
  have hpow : β ^ p.length ≤ β ^ (1 + G * k) := pow_le_pow_right₀ hβ hlen
  have hbpos : (0 : ℤ) < β ^ p.length := pow_pos (by omega) _
  have habs := abs_encoded_le β hβ p
  have hl1nn := l1_nonneg p
  have : |encoded β p| ≤ (l1 g₀ + l1 g₁ + l1 g₂) ^ k * β ^ (1 + G * k) := by
    calc |encoded β p| ≤ l1 p * β ^ p.length := habs
      _ ≤ (l1 g₀ + l1 g₁ + l1 g₂) ^ k * β ^ (1 + G * k) := by
          apply mul_le_mul hl1p hpow hbpos.le
          exact le_trans hl1nn hl1p
  omega

end Polynomial.Int
