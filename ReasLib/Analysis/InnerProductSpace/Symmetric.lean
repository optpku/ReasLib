/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Spectrum

section

open Matrix
open scoped BigOperators Matrix

noncomputable section

@[expose] public section

variable {n : ℕ}

/-- A symmetric operator that commutes with another operator preserves
each eigenspace of the latter, and its restriction to that eigenspace remains symmetric. -/
lemma symmetric_restrict_eigenspace_of_commute
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C D : E →ₗ[ℝ] E} (hC : C.IsSymmetric) (hCD : Commute C D) (μ : ℝ) :
    let hInv : ∀ v ∈ Module.End.eigenspace D μ, C v ∈ Module.End.eigenspace D μ :=
      fun _ hv => Module.End.mapsTo_genEigenspace_of_comm hCD.symm μ 1 hv
    (C.restrict hInv).IsSymmetric := by
  dsimp
  -- Commutation gives eigenspace invariance, so the symmetric operator restricts cleanly.
  exact hC.restrict_invariant (fun v hv =>
    Module.End.mapsTo_genEigenspace_of_comm hCD.symm μ 1 hv)

end

end
