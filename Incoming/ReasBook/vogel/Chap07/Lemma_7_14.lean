/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Order.Minimizer.FiniteDifference

/-!
# Finite differences at a minimizing index

At a minimizing index `mStar < n` of a real-valued sequence on `Set.Icc 0 n`,
the backward difference is nonpositive and the unit forward difference is
nonnegative. At `mStar = 0`, the backward difference vanishes by natural
number subtraction.
-/

/- vogel | Chap07.Lemma_7_14 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Lemma_7_14 -/
#check (_root_.IsMinOn.backwardDiff_nonpos :
  ∀ (F : ℕ → ℝ) (n mStar : ℕ), IsMinOn F (Set.Icc 0 n) mStar → mStar < n →
    F mStar - F (mStar - 1) ≤ 0)

#check (_root_.IsMinOn.fwdDiff_nonneg :
  ∀ (F : ℕ → ℝ) (n mStar : ℕ), IsMinOn F (Set.Icc 0 n) mStar → mStar < n →
    0 ≤ fwdDiff 1 F mStar)

public section

/-- Lemma 7.14 (1). If `mStar` minimizes `F` on `Set.Icc 0 n` and satisfies
`mStar < n`, then the backward first difference `F mStar - F (mStar - 1)` is
nonpositive. The source's lower-bound hypothesis `0 < mStar` is redundant over
`ℕ`. -/
theorem backwardDiff_nonpos_of_isMinOn
    (F : ℕ → ℝ) (n mStar : ℕ) (hmin : IsMinOn F (Set.Icc 0 n) mStar)
    (hmn : mStar < n) :
    F mStar - F (mStar - 1) ≤ 0 :=
  IsMinOn.backwardDiff_nonpos F n mStar hmin hmn

/-- Lemma 7.14 (2). If `mStar` minimizes `F` on `Set.Icc 0 n` and satisfies
`mStar < n`, then the forward first difference `fwdDiff 1 F mStar` is
nonnegative. The source's lower-bound hypothesis `0 < mStar` is redundant over
`ℕ`. -/
theorem forwardDiff_nonneg_of_isMinOn
    (F : ℕ → ℝ) (n mStar : ℕ) (hmin : IsMinOn F (Set.Icc 0 n) mStar)
    (hmn : mStar < n) :
    0 ≤ fwdDiff 1 F mStar :=
  IsMinOn.fwdDiff_nonneg F n mStar hmin hmn
