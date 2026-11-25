module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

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
