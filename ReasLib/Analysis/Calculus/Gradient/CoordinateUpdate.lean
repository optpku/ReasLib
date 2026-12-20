/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Lp.EuclideanTuple
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Derivative of a coordinate replacement slice

Consider a differentiable scalar function on a finite dependent product of real inner-product
spaces with the ℓ² norm and pairing. Hold all blocks of a tuple fixed except one. The Fréchet
derivative of the resulting slice at the original block is the Riesz functional of the
corresponding block of the ambient gradient. The derivative of the coordinate replacement map
inserts the variation into that block and is zero in the other blocks.
-/

public section

open scoped Gradient

noncomputable section

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

-- Local instance justification (noncanonical choice): raw-tuple derivatives use the transported ℓ² seminorm.
local instance (priority := 2000) coordinateUpdateRawTupleSeminormedAddCommGroup
    : SeminormedAddCommGroup ((i : ι) → Ei i) :=
  rawTupleNormedAddCommGroup.toSeminormedAddCommGroup

-- Local instance justification (noncanonical choice): the gradient uses the transported ℓ² norm and pairing.
attribute [local instance 2000] rawTupleNormedAddCommGroup rawTupleNormedSpace
  rawTupleInnerProductSpace rawTupleCompleteSpace

/-- The ambient Riesz functional evaluated on a singleton block direction is the Riesz
functional of the corresponding ambient vector coordinate evaluated on that direction. -/
private lemma ambientToDual_apply_single_eq_blockToDual_apply
    (i : ι) (v : (j : ι) → Ei j) (d : Ei i) :
    (InnerProductSpace.toDualMap ℝ ((j : ι) → Ei j) v) (Pi.single i d : (j : ι) → Ei j) =
      (InnerProductSpace.toDualMap ℝ (Ei i) (v i)) d := by
  rw [rawTupleToDual_apply, InnerProductSpace.toDualMap_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

omit [Fintype ι] in
/-- Applying the singleton family of linear maps inserts the block direction into the raw tuple. -/
private lemma rawSingletonLinearMap_apply_eq_single
    (i : ι) (d : Ei i) :
    (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (Ei i)))) d =
      (Pi.single i d : (j : ι) → Ei j) := by
  -- Compare coordinates directly: the inserted block is `d` and every other block vanishes.
  ext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

variable [FiniteDimensional ℝ ((i : ι) → Ei i)]

/-- For a differentiable real-valued function on a finite dependent ℓ² product, its slice
obtained by replacing coordinate `i` has derivative at `x i` given by the Riesz functional
of the `i`-th coordinate of the ambient gradient at `x`. -/
theorem DifferentiableAt.hasFDerivAt_coordinateUpdate
    {φ : ((i : ι) → Ei i) → ℝ} {x : (i : ι) → Ei i}
    (hφ : DifferentiableAt ℝ φ x) (i : ι) :
    HasFDerivAt (fun y : Ei i ↦ φ (Function.update x i y))
      (InnerProductSpace.toDualMap ℝ (Ei i) ((∇ φ x) i)) (x i) := by
  have hupdate :
      HasFDerivAt (Function.update x i)
        (.pi (Pi.single i (.id ℝ (Ei i)))) (x i) := by
    simpa using hasFDerivAt_update (𝕜 := ℝ) x (i := i) (x i)
  have hambient :
      HasFDerivAt φ (InnerProductSpace.toDualMap ℝ ((j : ι) → Ei j) (∇ φ x))
        (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hφ.hasGradientAt.hasFDerivAt
  have hdual :
      (InnerProductSpace.toDualMap ℝ ((j : ι) → Ei j) (∇ φ x)).comp
        (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (Ei i)))) =
      InnerProductSpace.toDualMap ℝ (Ei i) ((∇ φ x) i) := by
    ext d
    rw [ContinuousLinearMap.comp_apply, rawSingletonLinearMap_apply_eq_single]
    exact ambientToDual_apply_single_eq_blockToDual_apply i (∇ φ x) d
  simpa only [Function.comp_def, hdual] using hambient.comp (x i) hupdate
