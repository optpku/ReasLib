/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Alternating primal-dual parameters

At each step the parameter pair contains the current and predecessor values
of one sequence. Parity determines their order, and the sequence starts at
index `-1` to include the predecessor at step zero.

Scaling the pair between consecutive steps gives a recurrence relating the
successor to the predecessor. The step-size lemmas express a squared
step-size bound as an inequality in three consecutive parameter values.
-/

namespace ReasLib.Optimization.Duality

namespace switchingParameters

-- Proof sketch: the integer index `(k : ℤ)` is always at least `-1` because `k ≥ 0`.
/-- The current index `k` lies in `Set.Ici (-1 : ℤ)`. -/
public theorem currentIndex_mem (k : ℕ) :
    (-1 : ℤ) ≤ (k : ℤ) := by
  -- Reduce to Presburger arithmetic on the integer coercion of `k`.
  omega

/-- The integer evaluation index `k` in the interval starting at `-1`. -/
@[expose] public def currentIndex (k : ℕ) : Set.Ici (-1 : ℤ) :=
  ⟨(k : ℤ), currentIndex_mem k⟩

-- Proof sketch: rewrite `-1 ≤ (k : ℤ) - 1` as `0 ≤ (k : ℤ)`.
/-- The predecessor index `k - 1` lies in `Set.Ici (-1 : ℤ)`. -/
public theorem predIndex_mem (k : ℕ) :
    (-1 : ℤ) ≤ (k : ℤ) - 1 := by
  -- Normalize the predecessor inequality to the same arithmetic fact about `k`.
  omega

/-- The integer predecessor `k - 1` in the interval starting at `-1`. -/
@[expose] public def predIndex (k : ℕ) : Set.Ici (-1 : ℤ) :=
  ⟨(k : ℤ) - 1, predIndex_mem k⟩

-- Proof sketch: since `(k : ℤ) + 1 ≥ 1`, it is certainly at least `-1`.
/-- The successor index `k + 1` lies in `Set.Ici (-1 : ℤ)`. -/
public theorem succIndex_mem (k : ℕ) :
    (-1 : ℤ) ≤ (k : ℤ) + 1 := by
  -- The successor inequality is again a direct Presburger arithmetic consequence.
  omega

/-- The integer successor `k + 1` in the interval starting at `-1`. -/
@[expose] public def succIndex (k : ℕ) : Set.Ici (-1 : ℤ) :=
  ⟨(k : ℤ) + 1, succIndex_mem k⟩

/-- The current index at step `k + 1` is the successor index at step `k`. -/
public theorem currentIndex_add_one (k : ℕ) : currentIndex (k + 1) = succIndex k := by
  apply Subtype.ext
  change ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1
  omega

end switchingParameters

universe u

variable {M : Type u}

/-- For a sequence `α_k` indexed by integers `k ≥ -1`,
`switchingParameters α k = (λ₁,k, λ₂,k)`, where for even `k` one has
`λ₁,k = α_{k-1}` and `λ₂,k = α_k`, while for odd `k` one has
`λ₁,k = α_k` and `λ₂,k = α_{k-1}`. -/
@[expose] public def switchingParameters (α : Set.Ici (-1 : ℤ) → M) (k : ℕ) : M × M :=
  if Even k then
    (α (switchingParameters.predIndex k), α (switchingParameters.currentIndex k))
  else
    (α (switchingParameters.currentIndex k), α (switchingParameters.predIndex k))

namespace switchingParameters

-- Proof sketch: unfold `switchingParameters` and simplify the parity split using `hk`.
/-- For an even step, the switching-parameter pair is `(α_{k-1}, α_k)`. -/
public theorem of_even (α : Set.Ici (-1 : ℤ) → M) {k : ℕ} (hk : Even k) :
    switchingParameters α k =
      (α (predIndex k), α (currentIndex k)) := by
  -- Normalize the parity split using the supplied evenness witness.
  simp [switchingParameters, hk]

-- Proof sketch: unfold `switchingParameters` and simplify the parity split using `hk`.
/-- For an odd step, the switching-parameter pair is `(α_k, α_{k-1})`. -/
public theorem of_odd (α : Set.Ici (-1 : ℤ) → M) {k : ℕ} (hk : Odd k) :
    switchingParameters α k =
      (α (currentIndex k), α (predIndex k)) := by
  -- Convert oddness into the negation of the even branch, then simplify the `if`.
  have hk_not_even : ¬ Even k := Nat.not_even_iff_odd.2 hk
  simp [switchingParameters, hk_not_even]

-- Proof sketch: take the first projection of `of_even`.
/-- For even `k`, the first switching parameter equals `α_{k-1}`. -/
public theorem fst_of_even (α : Set.Ici (-1 : ℤ) → M) {k : ℕ} (hk : Even k) :
    (switchingParameters α k).1 = α (predIndex k) := by
  -- Project the even-branch pair identity to its first coordinate.
  simpa using congrArg Prod.fst (of_even α hk)

-- Proof sketch: take the second projection of `of_even`.
/-- For even `k`, the second switching parameter equals `α_k`. -/
public theorem snd_of_even (α : Set.Ici (-1 : ℤ) → M) {k : ℕ} (hk : Even k) :
    (switchingParameters α k).2 = α (currentIndex k) := by
  -- Project the even-branch pair identity to its second coordinate.
  simpa using congrArg Prod.snd (of_even α hk)

-- Proof sketch: take the first projection of `of_odd`.
/-- For odd `k`, the first switching parameter equals `α_k`. -/
public theorem fst_of_odd (α : Set.Ici (-1 : ℤ) → M) {k : ℕ} (hk : Odd k) :
    (switchingParameters α k).1 = α (currentIndex k) := by
  -- Project the odd-branch pair identity to its first coordinate.
  simpa using congrArg Prod.fst (of_odd α hk)

-- Proof sketch: take the second projection of `of_odd`.
/-- For odd `k`, the second switching parameter equals `α_{k-1}`. -/
public theorem snd_of_odd (α : Set.Ici (-1 : ℤ) → M) {k : ℕ} (hk : Odd k) :
    (switchingParameters α k).2 = α (predIndex k) := by
  -- Project the odd-branch pair identity to its second coordinate.
  simpa using congrArg Prod.snd (of_odd α hk)

/-- If each step scales the switching-parameter pair of a real sequence `α` by
`1 - τ k`, then at every natural step `k` the successor value `α_{k+1}` equals
`(1 - τ k) * α_{k-1}`. -/
public theorem succ_eq_one_sub_mul_pred
    (α : Set.Ici (-1 : ℤ) → ℝ) (τ : ℕ → ℝ)
    (hparameters :
      ∀ k : ℕ, switchingParameters α (k + 1) = (1 - τ k) • switchingParameters α k)
    (k : ℕ) :
    α (succIndex k) = (1 - τ k) * α (predIndex k) := by
  -- The pair scales in both coordinates. Parity determines which coordinate stores `α_{k-1}`.
  rcases Nat.even_or_odd k with hk | hk
  · -- For even `k`, the first coordinate carries `α_{k-1}` at step `k`
    -- and `α_{k+1}` at step `k + 1`.
    have hfst := congrArg Prod.fst (hparameters k)
    rw [of_odd α (Even.add_one hk), of_even α hk] at hfst
    simpa [currentIndex_add_one, smul_eq_mul] using hfst
  · -- For odd `k`, the second coordinate carries `α_{k-1}` at step `k`
    -- and `α_{k+1}` at step `k + 1`.
    have hsnd := congrArg Prod.snd (hparameters k)
    rw [of_even α (Odd.add_one hk), of_odd α hk] at hsnd
    simpa [currentIndex_add_one, smul_eq_mul] using hsnd

end switchingParameters

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Suppose the predecessor `aPrev` is nonzero, the product `p` equals `aCurr * aPrev`,
and the step size `t` equals `1 - aNext / aPrev`. The bound
`t ^ 2 ≤ (aNext / aPrev) * p` is equivalent to the three-term inequality
`(aNext - aPrev) ^ 2 ≤ aNext * aCurr * aPrev ^ 2`.
The square of `t` is the squared difference divided by the positive square of `aPrev`. -/
public theorem switchingStepSize_sq_le_iff_scalar
    {aPrev aCurr aNext p t : 𝕜} (hPrev : aPrev ≠ 0)
    (hp : p = aCurr * aPrev) (ht : t = 1 - aNext / aPrev) :
    t ^ (2 : ℕ) ≤ (aNext / aPrev) * p ↔
      (aNext - aPrev) ^ (2 : ℕ) ≤ aNext * aCurr * aPrev ^ (2 : ℕ) := by
  have hRight : (aNext / aPrev) * (aCurr * aPrev) = aNext * aCurr := by
    rw [mul_comm aCurr aPrev, ← mul_assoc, div_mul_cancel₀ _ hPrev]
  rw [ht, one_sub_div hPrev, div_pow, sub_sq_comm aPrev aNext, hp, hRight,
    div_le_iff₀ (sq_pos_of_ne_zero hPrev)]

/-- At a natural step `k`, suppose `α` is nonzero at the integer predecessor `k - 1`,
the product of `lambda₁ k` and `lambda₂ k` equals the product of the current and predecessor
values of `α`, and `τ k` is one minus the ratio of the successor to predecessor values.
Then the squared step-size bound by that ratio times the parameter product is equivalent
to the squared successor–predecessor difference being bounded by the product of the
successor value, current value, and squared predecessor value. -/
public theorem switchingStepSize_sq_le_iff
    (α : Set.Ici (-1 : ℤ) → 𝕜) (lambda₁ lambda₂ τ : ℕ → 𝕜) (k : ℕ)
    (hα_pred_ne : α (switchingParameters.predIndex k) ≠ 0)
    (hprod : lambda₁ k * lambda₂ k =
      α (switchingParameters.currentIndex k) *
        α (switchingParameters.predIndex k))
    (hτ : τ k = 1 - α (switchingParameters.succIndex k) /
      α (switchingParameters.predIndex k)) :
    τ k ^ (2 : ℕ) ≤
        (α (switchingParameters.succIndex k) /
          α (switchingParameters.predIndex k)) * (lambda₁ k * lambda₂ k) ↔
      (α (switchingParameters.succIndex k) -
        α (switchingParameters.predIndex k)) ^ (2 : ℕ) ≤
        α (switchingParameters.succIndex k) *
          α (switchingParameters.currentIndex k) *
          (α (switchingParameters.predIndex k)) ^ (2 : ℕ) :=
  switchingStepSize_sq_le_iff_scalar hα_pred_ne hprod hτ

/-- At a natural step `k`, suppose the predecessor and successor values of `α` are
positive, the parameter product `lambda₁ k * lambda₂ k` equals the current value
times the predecessor value, and `τ k` is one minus the successor-to-predecessor
ratio. Then `(τ k) ^ 2 / (1 - τ k) ≤ lambda₁ k * lambda₂ k` is equivalent to
the squared difference of the successor and predecessor values being bounded by
the successor value times the current value times the squared predecessor value. -/
public theorem switchingStepSize_sq_div_le_iff
    (α : Set.Ici (-1 : ℤ) → 𝕜) (lambda₁ lambda₂ τ : ℕ → 𝕜) (k : ℕ)
    (hα_pred_pos : 0 < α (switchingParameters.predIndex k))
    (hα_succ_pos : 0 < α (switchingParameters.succIndex k))
    (hprod : lambda₁ k * lambda₂ k =
      α (switchingParameters.currentIndex k) * α (switchingParameters.predIndex k))
    (hτ : τ k = 1 - α (switchingParameters.succIndex k) / α (switchingParameters.predIndex k)) :
    τ k ^ (2 : ℕ) / (1 - τ k) ≤ lambda₁ k * lambda₂ k ↔
      (α (switchingParameters.succIndex k) - α (switchingParameters.predIndex k)) ^ (2 : ℕ) ≤
        α (switchingParameters.succIndex k) * α (switchingParameters.currentIndex k) *
          (α (switchingParameters.predIndex k)) ^ (2 : ℕ) := by
  have hdenom : 1 - τ k =
      α (switchingParameters.succIndex k) / α (switchingParameters.predIndex k) := by
    rw [hτ, sub_sub_cancel]
  rw [hdenom]
  exact (div_le_iff₀' (div_pos hα_succ_pos hα_pred_pos)).trans
    (switchingStepSize_sq_le_iff α lambda₁ lambda₂ τ k (ne_of_gt hα_pred_pos) hprod hτ)

end ReasLib.Optimization.Duality
