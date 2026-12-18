/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact affine replies on an interval

A window specifies a set of surviving minimizers and a pointwise upper
bound for future affine cuts. A reply exposes the bound at the query
and leaves the next window below it everywhere. This condition is what
preserves exact values of earlier queries, including those in other
coordinates of a maximum.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary

/-- A one-dimensional set of possible minimizers and an upper envelope. -/
structure Envelope where
  flat : Set ℝ
  cap : ℝ → ℝ

namespace Envelope

/-- Expose an affine function at `x` and retain the window `u`. -/
structure Reply (w : Envelope) (M x : ℝ) (u : Envelope) (a b : ℝ) : Prop where
  slope : |a| ≤ M
  touches : a * x + b = w.cap x
  under : ∀ t, a * t + b ≤ w.cap t
  smaller : u.flat ⊆ w.flat
  low : ∀ t ∈ u.flat, a * t + b ≤ 0
  decreases : ∀ t, u.cap t ≤ w.cap t

/-- `k` further queries, including a possible final challenge at the
proposed answer, can each expose a cut at least `p` high. -/
def Ready (M p : ℝ) : ℕ → Envelope → Prop
  | 0, w => w.flat.Nonempty ∧ ∀ x, w.cap x = 0
  | k + 1, w => w.flat.Nonempty ∧ (∀ x, p ≤ w.cap x) ∧
      ∀ x, ∃ u a b, w.Reply M x u a b ∧ Ready M p k u

variable {M p : ℝ} {k : ℕ} {u w : Envelope}

theorem Ready.nonempty (h : Ready M p k w) : w.flat.Nonempty := by
  cases k <;> exact h.1

def reflect (w : Envelope) : Envelope :=
  ⟨{t | -t ∈ w.flat}, fun t => w.cap (-t)⟩

@[simp] theorem reflect_reflect (w : Envelope) : w.reflect.reflect = w := by
  cases w
  simp [reflect]

theorem Reply.reflect {x a b : ℝ} (h : w.Reply M (-x) u a b) :
    w.reflect.Reply M x u.reflect (-a) b where
  slope := by rw [abs_neg]; exact h.slope
  touches := by rw [neg_mul, ← mul_neg]; exact h.touches
  under t := by rw [neg_mul, ← mul_neg]; exact h.under (-t)
  smaller := fun _ ht => h.smaller ht
  low t ht := by rw [neg_mul, ← mul_neg]; exact h.low (-t) ht
  decreases t := h.decreases (-t)

theorem Ready.reflect (h : Ready M p k w) : Ready M p k w.reflect := by
  induction k generalizing w with
  | zero =>
    obtain ⟨t, ht⟩ := h.nonempty
    exact ⟨⟨-t, by simpa [Envelope.reflect]⟩, fun x => h.2 (-x)⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := h.nonempty
    refine ⟨⟨-t, by simpa [Envelope.reflect]⟩, fun x => h.2.1 (-x), fun x => ?_⟩
    obtain ⟨u, a, b, hu, hr⟩ := h.2.2 (-x)
    exact ⟨u.reflect, -a, b, hu.reflect, ih hr⟩

end Envelope

end ValueAdversary
