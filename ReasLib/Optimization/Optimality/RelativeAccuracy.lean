module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic

@[expose] public section

universe u

section

variable {α : Type u} [Semiring α] [Preorder α]

/-- An attained value `fBar` has relative accuracy `delta` with respect to a positive reference
value `fStar` when `fStar ≤ fBar ≤ (1 + delta) * fStar`. -/
def IsRelativeAccuracy (fStar delta fBar : α) : Prop :=
  0 < fStar ∧ fStar ≤ fBar ∧ fBar ≤ (1 + delta) * fStar

end

/-- Unfolding `IsRelativeAccuracy fStar delta fBar` gives positivity of `fStar` together with the
two-sided relative bound on `fBar`. The nonnegativity of `delta` is derived separately from these
inequalities. -/
theorem isRelativeAccuracy_iff {α : Type u} [Semiring α] [Preorder α]
    (fStar delta fBar : α) :
    IsRelativeAccuracy fStar delta fBar ↔
      0 < fStar ∧ fStar ≤ fBar ∧ fBar ≤ (1 + delta) * fStar :=
  Iff.rfl

section

variable {α : Type u} [Semiring α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
  [MulPosStrictMono α]

/-- In a linearly ordered semiring with additive order cancellation and strict monotonicity
under multiplication on the right by a positive factor, relative accuracy forces the
relative-error parameter `delta` to be nonnegative. -/
theorem isRelativeAccuracy_delta_nonneg {fStar delta fBar : α}
    (h : IsRelativeAccuracy fStar delta fBar) :
    0 ≤ delta := by
  rcases h with ⟨hfStar_pos, hfStar_le_fBar, hfBar_le⟩
  have hbound : fStar ≤ (1 + delta) * fStar :=
    hfStar_le_fBar.trans hfBar_le
  have hdelta_mul : 0 ≤ delta * fStar := by
    have hsum : fStar ≤ fStar + delta * fStar := by
      simpa [add_mul, one_mul, add_assoc, add_left_comm, add_comm] using hbound
    exact (le_add_iff_nonneg_right fStar).1 hsum
  exact nonneg_of_mul_nonneg_left hdelta_mul hfStar_pos

end
