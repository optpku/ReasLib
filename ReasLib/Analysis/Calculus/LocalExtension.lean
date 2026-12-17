/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Global representatives of differentiable germs

Multiplication by a bump preserves a function near a point and removes the need
for any regularity outside the neighborhood on which the function is smooth.
-/

public section

open Filter Topology

/-- A function of finite differentiability order at one point agrees locally with a
globally differentiable function of the same order. -/
theorem ContDiffAt.exists_contDiff_eventuallyEq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf.eventually (by simp))
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun y => b y • f y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · rw [b.tsupport_eq] at hy
      exact (b.contDiff (n := n)).contDiffAt.smul (hball hy)
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change b z = 0 at hz
      exact (congrArg (· • f z) hz).trans (zero_smul ℝ _)
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    exact (congrArg (· • f y) hy).trans (one_smul ℝ _)
