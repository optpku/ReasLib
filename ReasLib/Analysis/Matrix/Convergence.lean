/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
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

/-- An injective matrix map reflects convergence of a sequence from convergence
of its image, and the image limit lies in the matrix range. -/
theorem exists_tendsto_of_mulVec_tendsto {n m : ℕ}
    (L : Matrix (Fin m) (Fin n) ℝ) (s : ℕ → Fin n → ℝ) (q : Fin m → ℝ)
    (hL : Function.Injective L.mulVec)
    (hlim : Filter.Tendsto (fun k ↦ L.mulVec (s k)) Filter.atTop (nhds q)) :
    ∃ x, L.mulVec x = q ∧ Filter.Tendsto s Filter.atTop (nhds x) := by
  -- Regard matrix multiplication as a finite-dimensional linear closed embedding.
  have hker : LinearMap.ker L.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    simpa only [Matrix.coe_mulVecLin] using hL
  have hclosed : Topology.IsClosedEmbedding L.mulVecLin :=
    LinearMap.isClosedEmbedding_of_injective hker
  -- Closedness of the range supplies a preimage of the proposed image limit.
  have hq : q ∈ Set.range L.mulVecLin := by
    refine hclosed.isClosed_range.mem_of_tendsto hlim ?_
    exact Filter.Eventually.of_forall fun k ↦ ⟨s k, rfl⟩
  obtain ⟨x, hx⟩ := hq
  change L.mulVec x = q at hx
  refine ⟨x, hx, Matrix.tendsto_of_mulVec_tendsto L hL ?_⟩
  rwa [hx]

end Matrix
