/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct

/-!
# Sequential limiting subgradients in inner product spaces

The limiting subdifferential of a real-valued function consists of norm
limits of vector Fréchet subgradients along sequences of points converging
to the base point and with objective values converging to the base value.
The construction applies in any real inner product space. A Fréchet
subgradient gives a limiting subgradient by taking constant sequences.
-/

@[expose] public section

section
open InnerProductSpace

open Set Filter Topology

/- Sequential limiting vector subdifferentials retain vector witnesses and function-value
convergence. In an incomplete space this is not defined as a dual limiting preimage. -/
def innerProductLimitingSubdifferentialAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (x : E) : Set E :=
  {v₀ | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
    Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) ∧
    ∃ v : ℕ → E, Tendsto v atTop (𝓝 v₀) ∧
      ∀ n, v n ∈ innerProductFrechetSubdifferentialAt f (u n)}

/- Constant witnesses embed a Frechet vector support into the sequential limiting set. -/
theorem innerProductFrechetSubdifferentialAt_subset_limiting {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (x : E) :
    innerProductFrechetSubdifferentialAt f x ⊆ innerProductLimitingSubdifferentialAt f x := by
  intro v hv
  exact ⟨fun _ => x, tendsto_const_nhds, tendsto_const_nhds,
    fun _ => v, tendsto_const_nhds, fun _ => hv⟩
