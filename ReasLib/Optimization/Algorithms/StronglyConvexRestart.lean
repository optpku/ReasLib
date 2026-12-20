/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A half-gap restart index for strong convexity

A positive iteration count is admissible when the inverse-power rate bound
`2^(5/2) * c * M_f * Δ₀^(3/2) / k^p` is at most half the initial
objective gap `Δ₀`. For positive `p` and `Δ₀`, the admissible set is nonempty
because the denominator grows without bound. The module defines the least
admissible index and proves its positivity and comparison with any admissible
iteration count.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 5.
-/

public section

noncomputable section

/-- The set of positive iteration counts `k ≥ 1` for which the strong-convexity global-rate bound
`2^(5/2) * c * M_f * (f(x₀) - f*)^(3/2) / k^p` is already at most half of the initial
suboptimality `f(x₀) - f*`. -/
@[expose] def stronglyConvexHalfGapAdmissibleIndices
    (c : ℝ) (Mf : NNReal) (p initialGap : ℝ) : Set ℕ :=
  {k | 1 ≤ k ∧
    (Real.rpow (2 : ℝ) (5 / 2 : ℝ) * c * (Mf : ℝ) * Real.rpow initialGap (3 / 2 : ℝ)) /
        Real.rpow (k : ℝ) p ≤
      initialGap / 2}

-- Proof sketch: unfold `stronglyConvexHalfGapAdmissibleIndices`; membership is exactly the
-- displayed inequality from the definition.
/-- Membership in `stronglyConvexHalfGapAdmissibleIndices c M_f p Δ₀` is equivalent to saying
that `k` is positive and satisfies the displayed half-gap inequality. -/
@[simp] theorem mem_stronglyConvexHalfGapAdmissibleIndices_iff
    (c : ℝ) (Mf : NNReal) (p initialGap : ℝ) (k : ℕ) :
    k ∈ stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap ↔
      1 ≤ k ∧
        (Real.rpow (2 : ℝ) (5 / 2 : ℝ) * c * (Mf : ℝ) * Real.rpow initialGap (3 / 2 : ℝ)) /
            Real.rpow (k : ℝ) p ≤
          initialGap / 2 :=
  Iff.rfl

-- Proof sketch: if `initialGap > 0` and `p > 0`, then `k ↦ k^p` tends to `+∞`, so the displayed
-- inequality eventually holds; the positivity side condition is handled by choosing `k ≥ 1`.
/-- For a positive initial gap and a positive exponent `p`, the set of positive iteration counts
at which the strong-convexity rate bound reaches half the initial gap is nonempty. -/
theorem stronglyConvexHalfGapAdmissibleIndices_nonempty
    {c p initialGap : ℝ} {Mf : NNReal} (hp : 0 < p) (hgap : 0 < initialGap) :
    (stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap).Nonempty := by
  -- Freeze the numerator of the displayed rate bound so the proof splits on its sign only once.
  let A :=
    Real.rpow (2 : ℝ) (5 / 2 : ℝ) * c * (Mf : ℝ) * Real.rpow initialGap (3 / 2 : ℝ)
  have hhalf : 0 < initialGap / 2 := by
    linarith
  by_cases hA : A ≤ 0
  · -- If the numerator is nonpositive, the first positive index `k = 1` is already admissible.
    refine ⟨1, ?_⟩
    rw [mem_stronglyConvexHalfGapAdmissibleIndices_iff]
    constructor
    · norm_num
    · have hden : 0 < Real.rpow (1 : ℝ) p := by
        exact Real.rpow_pos_of_pos (by norm_num) p
      have hfrac : A / Real.rpow (1 : ℝ) p ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg hA hden.le
      have htarget : A / Real.rpow (1 : ℝ) p ≤ initialGap / 2 := by
        exact le_trans hfrac hhalf.le
      simpa [A] using htarget
  · -- Otherwise `k ↦ k^p` tends to `+∞`, so some positive denominator dominates the threshold.
    have ht :
        Filter.Tendsto (fun k : ℕ ↦ Real.rpow (k : ℝ) p) Filter.atTop Filter.atTop := by
      exact (tendsto_rpow_atTop hp).comp
        (tendsto_natCast_atTop_atTop : Filter.Tendsto ((↑) : ℕ → ℝ) Filter.atTop Filter.atTop)
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp ht (A / (initialGap / 2))
    refine ⟨N + 1, ?_⟩
    rw [mem_stronglyConvexHalfGapAdmissibleIndices_iff]
    constructor
    · exact Nat.succ_le_succ (Nat.zero_le N)
    · have hkden : 0 < Real.rpow ((N + 1 : ℕ) : ℝ) p := by
        have hkpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by
          positivity
        exact Real.rpow_pos_of_pos hkpos p
      have hbound : A / (initialGap / 2) ≤ Real.rpow ((N + 1 : ℕ) : ℝ) p := by
        exact hN (N + 1) (Nat.le_succ N)
      have hmul' : A ≤ Real.rpow ((N + 1 : ℕ) : ℝ) p * (initialGap / 2) := by
        exact (div_le_iff₀ hhalf).1 hbound
      have hmul : A ≤ (initialGap / 2) * Real.rpow ((N + 1 : ℕ) : ℝ) p := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul'
      have htarget : A / Real.rpow ((N + 1 : ℕ) : ℝ) p ≤ initialGap / 2 := by
        exact (div_le_iff₀ hkden).2 hmul
      simpa [A] using htarget

/-- The natural infimum of the half-gap admissible iteration counts. When the admissible set is
nonempty, this is the first positive integer `k` for which the strong-convexity global-rate bound
`2^(5/2) * c * M_f * initialGap^(3/2) / k^p ≤ initialGap / 2` holds. It is zero when the set is
empty. -/
@[expose] def stronglyConvexHalfGapIndex
    (c : ℝ) (Mf : NNReal) (p initialGap : ℝ) : ℕ :=
  sInf (stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap)

-- Proof sketch: unfold `stronglyConvexHalfGapIndex` and apply `Nat.sInf_mem` to the admissible
-- index set.
/-- If the half-gap admissible set is nonempty, its least element is the half-gap index. -/
theorem isLeast_stronglyConvexHalfGapIndex
    (c : ℝ) (Mf : NNReal) (p initialGap : ℝ)
    (hnonempty : (stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap).Nonempty) :
    IsLeast
      (stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap)
      (stronglyConvexHalfGapIndex c Mf p initialGap) := by
  refine ⟨Nat.sInf_mem hnonempty, fun k hk ↦ Nat.sInf_le hk⟩

-- Proof sketch: extract the positivity clause from the least-element certificate
-- `isLeast_stronglyConvexHalfGapIndex`.
/-- The half-gap index is positive whenever the half-gap admissible set is nonempty. -/
theorem one_le_stronglyConvexHalfGapIndex
    (c : ℝ) (Mf : NNReal) (p initialGap : ℝ)
    (hnonempty : (stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap).Nonempty) :
    1 ≤ stronglyConvexHalfGapIndex c Mf p initialGap := by
  exact (isLeast_stronglyConvexHalfGapIndex c Mf p initialGap hnonempty).1.1

-- Proof sketch: any admissible positive index belongs to the defining set, so the least
-- admissible index is bounded above by it.
/-- Every half-gap admissible iteration count bounds the half-gap index from above. -/
theorem stronglyConvexHalfGapIndex_le_of_mem
    (c : ℝ) (Mf : NNReal) (p initialGap : ℝ) {k : ℕ}
    (hk : k ∈ stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap) :
    stronglyConvexHalfGapIndex c Mf p initialGap ≤ k := by
  exact (isLeast_stronglyConvexHalfGapIndex c Mf p initialGap ⟨k, hk⟩).2 hk
