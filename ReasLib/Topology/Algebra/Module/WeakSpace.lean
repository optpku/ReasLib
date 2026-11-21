module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

public section

universe u v w

namespace WeakSpace

/-- The map on weak topologies induced by a function `F : Q → Y`
between real inner product spaces. -/
@[expose] noncomputable def mapFun {Q : Type u} {Y : Type v}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : Q → Y) : WeakSpace ℝ Q → WeakSpace ℝ Y :=
  fun q ↦ toWeakSpace ℝ Y (F ((toWeakSpace ℝ Q).symm q))

/-- Evaluating the transported function at the canonical weak-space image of `q`
gives the canonical weak-space image of `F q`. -/
@[simp] theorem mapFun_apply {Q : Type u} {Y : Type v}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : Q → Y) (q : Q) :
    mapFun F (toWeakSpace ℝ Q q) = toWeakSpace ℝ Y (F q) := by
  simp only [mapFun, LinearEquiv.symm_apply_apply]

/-- A map from a topological space into a real or complex normed space with its weak
topology is continuous if and only if its composition with every continuous linear
functional is continuous. -/
-- The weak topology is induced by the scalar evaluations of the continuous dual.
theorem continuous_iff_forall_dual_apply
    {𝕜 : Type u} {E : Type v} {α : Type w} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace α] {f : α → WeakSpace 𝕜 E} :
    Continuous f ↔
      ∀ l : WeakDual 𝕜 E, Continuous fun a ↦ l ((toWeakSpace 𝕜 E).symm (f a)) := by
  change Continuous f ↔ ∀ l : WeakDual 𝕜 E, Continuous fun a ↦ l (show E from f a)
  constructor
  · intro hf l
    simpa only [Function.comp_def, LinearMap.flip_apply, topDualPairing_apply,
      WeakDual.toStrongDual_apply] using
      (WeakBilin.eval_continuous ((topDualPairing 𝕜 E).flip) (WeakDual.toStrongDual l)).comp hf
  · intro h
    exact WeakBilin.continuous_of_continuous_eval ((topDualPairing 𝕜 E).flip) fun l ↦ by
      simpa only [LinearMap.flip_apply, topDualPairing_apply, StrongDual.toWeakDual_apply] using
        h (StrongDual.toWeakDual l)

/-- Finite-dimensionality transports along the canonical linear equivalence
`toWeakSpace ℝ H : H ≃ₗ[ℝ] WeakSpace ℝ H`. -/
instance instFiniteDimensional
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    FiniteDimensional ℝ (WeakSpace ℝ H) :=
  (toWeakSpace ℝ H).finiteDimensional

end WeakSpace
