/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Maps and continuity for weak topologies

Functions between real inner product spaces can be transported to their weak
spaces via the canonical linear equivalences. For a real or complex normed
space, continuity of a map into its weak topology can be tested by composing
with every continuous linear functional. Passing to the weak space also
preserves finite-dimensionality for real inner product spaces.

A continuous affine map between real normed spaces is weak-to-weak continuous
because its continuous linear part is weak-to-weak continuous and its remaining
term is a constant translation. It consequently preserves weak convergence
of nets.
-/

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
      WeakDual.toStrongDual_apply] using!
      (WeakBilin.eval_continuous ((topDualPairing 𝕜 E).flip) (WeakDual.toStrongDual l)).comp hf
  · intro h
    exact WeakBilin.continuous_of_continuous_eval ((topDualPairing 𝕜 E).flip) fun l ↦ by
      simpa only [LinearMap.flip_apply, topDualPairing_apply, StrongDual.toWeakDual_apply] using!
        h (StrongDual.toWeakDual l)

/-- Finite-dimensionality transports along the canonical linear equivalence
`toWeakSpace ℝ H : H ≃ₗ[ℝ] WeakSpace ℝ H`. -/
instance instFiniteDimensional
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    FiniteDimensional ℝ (WeakSpace ℝ H) :=
  (toWeakSpace ℝ H).finiteDimensional

end WeakSpace

open Filter
open scoped Topology

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

namespace ContinuousAffineMap

/-- After transport to the weak spaces, a continuous affine map is the sum of its weakly
continuous linear part and the constant translation by its value at zero. -/
private lemma weakSpace_eq_map_add_const (T : H →ᴬ[ℝ] K) :
    (fun x : WeakSpace ℝ H ↦ toWeakSpace ℝ K (T ((toWeakSpace ℝ H).symm x))) =
      fun x : WeakSpace ℝ H ↦ WeakSpace.map T.contLinear x + toWeakSpace ℝ K (T 0) := by
  funext x
  rw [WeakSpace.map_apply T.contLinear x]
  let y := (toWeakSpace ℝ H).symm x
  let f : H →ᵃ[ℝ] K := T
  change f y = f.linear y + f 0
  simpa only [Pi.add_apply] using congrFun f.decomp y

end ContinuousAffineMap

-- Decompose the continuous affine map into its continuous linear part and its value at zero.
-- The linear part is weak-to-weak continuous via `WeakSpace.map`, and translation by a fixed
-- vector is a homeomorphism for the weak topology.
/-- A continuous affine map between real normed spaces is continuous from the weak topology
on the domain to the weak topology on the codomain. -/
theorem continuousAffineMap_continuous_toWeakSpace (T : H →ᴬ[ℝ] K) :
    Continuous fun x : WeakSpace ℝ H ↦ toWeakSpace ℝ K (T ((toWeakSpace ℝ H).symm x)) := by
  rw [ContinuousAffineMap.weakSpace_eq_map_add_const]
  exact (WeakSpace.map T.contLinear).continuous.add continuous_const

-- Apply weak continuity to the net and use preservation of `Tendsto` under composition.
/-- A weakly convergent directed net remains weakly convergent after application of a continuous
affine map between real normed spaces. -/
theorem continuousAffineMap_tendsto_toWeakSpace
    {A : Type w} [Preorder A] [IsDirectedOrder A] (T : H →ᴬ[ℝ] K) {ξ : A → H} {x : H}
    (hξ : Tendsto (fun a ↦ toWeakSpace ℝ H (ξ a)) atTop (𝓝 (toWeakSpace ℝ H x))) :
    Tendsto (fun a ↦ toWeakSpace ℝ K (T (ξ a))) atTop (𝓝 (toWeakSpace ℝ K (T x))) := by
  have hT :
      Continuous fun y : WeakSpace ℝ H ↦ toWeakSpace ℝ K (T ((toWeakSpace ℝ H).symm y)) :=
    continuousAffineMap_continuous_toWeakSpace T
  exact (hT.tendsto (toWeakSpace ℝ H x)).comp hξ
