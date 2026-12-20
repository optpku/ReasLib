/-
Copyright (c) 2024 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Closed graph of the subdifferential within a set

For a lower semicontinuous real-valued function and a fixed test set, the
continuous-dual subdifferential has closed graph. For each point of the test
set, the affine support inequality cuts out a closed subset of the product
of the ambient space and its strong dual. The graph is the intersection of
these subsets.
-/

@[expose] public section

open Set

/-- The graph of the continuous-dual support relation on any fixed set is closed for
an arbitrary lower semicontinuous real-valued function. Convexity and completeness
are unnecessary, and the base point need not belong to the support set. -/
theorem isClosed_graph_subdifferentialWithinAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (s : Set E) (hf : LowerSemicontinuous f) :
    IsClosed {p : E × StrongDual ℝ E | p.2 ∈ subdifferentialWithinAt f s p.1} := by
  have he : {p : E × StrongDual ℝ E | p.2 ∈ subdifferentialWithinAt f s p.1} =
      ⋂y ∈ s, {p : E × StrongDual ℝ E | f p.1 + p.2 (y - p.1) ≤ f y} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_subdifferentialWithinAt]
  rw [he]
  apply isClosed_biInter
  intro y hy
  have hc : Continuous (fun p : E × StrongDual ℝ E => p.2 (y - p.1)) :=
    continuous_snd.clm_apply (continuous_const.sub continuous_fst)
  exact ((hf.comp continuous_fst).add hc.lowerSemicontinuous).isClosed_preimage (f y)
