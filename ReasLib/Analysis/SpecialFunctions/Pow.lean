/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

public section

open scoped Topology

/-- The real-power map on the product of positive real bases and real exponents is continuous. -/
public theorem Real.continuous_rpow_Ioi_prod :
    Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : ℝ) ^ p.2)) := by
  have hBase :
      Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : Set.Ioi (0 : ℝ)) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hExp : Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => p.2) :=
    continuous_snd
  have hSide : ∀ p : Set.Ioi (0 : ℝ) × ℝ, ((p.1 : ℝ) ≠ 0 ∨ 0 < p.2) :=
    fun p => Or.inl (ne_of_gt p.1.property)
  simpa using hBase.rpow hExp hSide
