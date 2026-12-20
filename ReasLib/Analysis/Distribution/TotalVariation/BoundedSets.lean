/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Normed
public import ReasLib.Analysis.Distribution.TotalVariation.Basic

/-!
# BV-bounded sets in `L¹`

A set of `L¹` functions on an open Euclidean domain is BV-bounded if the sum of the
`L¹` norm and distributional total variation admits a common real upper bound on the set.
The bound also applies to every subset and places the corresponding BV functions
in a closed ball for the BV norm.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- A set of `L¹(Ω)` functions is BV-bounded if a single real constant bounds
the sum of the `L¹(Ω)` norm and the distributional total variation of every
function in the set. -/
@[expose]
def IsBVBounded
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) : Prop :=
  ∃ C : ℝ, ∀ ⦃f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)⦄, f ∈ S →
    ((‖f‖ : ℝ) : EReal) + totalVariation f ≤ (C : EReal)

/-- The defining BV-bound inequality for a BV-bounded set. -/
theorem IsBVBounded.norm_add_totalVariation_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))}
    (hS : IsBVBounded S) :
    ∃ C : ℝ, ∀ ⦃f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)⦄, f ∈ S →
      ((‖f‖ : ℝ) : EReal) + totalVariation f ≤ (C : EReal) :=
  hS

/-- A subset of a BV-bounded set is BV-bounded. -/
theorem IsBVBounded.mono
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {S T : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))}
    (hT : IsBVBounded T)
    (hST : S ⊆ T) :
    IsBVBounded S := by
  rcases hT with ⟨C, hC⟩
  exact ⟨C, fun {_f} hfS ↦ hC (hST hfS)⟩

/-- A family whose L¹ norms plus distributional total variations are uniformly bounded
is contained in a zero-centered closed ball for the BV norm. -/
lemma BV.subset_closedBall_of_isBVBounded
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (S : Set (BV Ω))
    (hS : IsBVBounded (BV.toL1 '' S)) :
    ∃ R : ℝ, S ⊆ Metric.closedBall (0 : BV Ω) R := by
  rcases hS.norm_add_totalVariation_le with ⟨C, hC⟩
  refine ⟨max C 0, ?_⟩
  intro u hu
  -- Convert the `‖·‖ + TV` estimate into a bound for the BV norm of `u`.
  rw [Metric.mem_closedBall, dist_zero_right]
  have hbound :
      ((‖u.toL1‖ : ℝ) : EReal) + totalVariation u.toL1 ≤ (C : EReal) := by
    exact hC ⟨u, hu, rfl⟩
  have hbot :
      (((‖u.toL1‖ : ℝ) : EReal) + totalVariation u.toL1) ≠ ⊥ := by
    exact (EReal.add_ne_bot_iff).2 ⟨EReal.coe_ne_bot ‖u.toL1‖, BV.lpTotalVariation_ne_bot u⟩
  have hnorm : ‖u‖ ≤ C := by
    rw [BV.norm_def]
    exact EReal.toReal_le_toReal hbound hbot (EReal.coe_ne_top C)
  exact hnorm.trans (le_max_left C 0)

end VariationalRegularization
