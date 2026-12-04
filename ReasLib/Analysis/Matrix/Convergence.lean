/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Convergence under injective matrix multiplication

An injective real matrix induces a closed embedding between
finite-dimensional coordinate spaces. If the images of a sequence
converge, their limit has a preimage, and the original sequence
converges to that preimage. The module also gives the convergence
implication when the preimage is specified in advance.
-/

public section

open Filter

namespace Matrix

/-- Injectivity of a finite-dimensional matrix map reflects convergence to a
specified compatible preimage. -/
lemma tendsto_of_mulVec_tendsto {n m : ℕ} (L : Matrix (Fin m) (Fin n) ℝ)
    (hL : Function.Injective L.mulVec) {s : ℕ → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Tendsto (fun k ↦ L.mulVec (s k)) atTop (nhds (L.mulVec x))) :
    Tendsto s atTop (nhds x) := by
  have hker : LinearMap.ker L.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    simpa only [Matrix.coe_mulVecLin] using hL
  have hc := LinearMap.isClosedEmbedding_of_injective hker
  exact hc.tendsto_nhds_iff.mpr h

end Matrix
