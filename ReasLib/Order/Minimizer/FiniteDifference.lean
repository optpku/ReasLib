module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

public section

namespace IsMinOn

/-- If a real-valued sequence `F` is minimized on `Set.Icc 0 n` at `mStar`
with `mStar < n`, its backward first difference
`F mStar - F (mStar - 1)` is nonpositive. At `mStar = 0`, the difference
vanishes by natural number subtraction. -/
theorem backwardDiff_nonpos
    (F : ℕ → ℝ) (n mStar : ℕ) (hmin : IsMinOn F (Set.Icc 0 n) mStar)
    (hmn : mStar < n) :
    F mStar - F (mStar - 1) ≤ 0 := by
  rw [isMinOn_iff] at hmin
  rw [sub_nonpos]
  exact hmin (mStar - 1) ⟨Nat.zero_le _, le_trans (Nat.pred_le _) (Nat.le_of_lt hmn)⟩

/-- If a real-valued sequence `F` is minimized on `Set.Icc 0 n` at `mStar`
with `mStar < n`, its unit forward difference `fwdDiff 1 F mStar` is
nonnegative. -/
theorem fwdDiff_nonneg
    (F : ℕ → ℝ) (n mStar : ℕ) (hmin : IsMinOn F (Set.Icc 0 n) mStar)
    (hmn : mStar < n) :
    0 ≤ fwdDiff 1 F mStar := by
  rw [isMinOn_iff] at hmin
  rw [fwdDiff, sub_nonneg]
  exact hmin (mStar + 1) ⟨Nat.zero_le _, Nat.add_one_le_iff.mpr hmn⟩

end IsMinOn
