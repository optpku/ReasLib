/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Analysis.Normed.Lp.CoordinateSlice
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Block gradients on finite ℓ² products

A block partial gradient is the corresponding coordinate of the joint gradient on a
finite ℓ² product of complete real inner product spaces. Pairing with a direction
supported in one block reduces the product inner product to the inner product in
that block. At a point of differentiability, the block partial gradient equals
the gradient of the slice obtained by fixing all other blocks.
-/

@[expose] public section

noncomputable section

open scoped Gradient

universe u v

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, CompleteSpace (E i)]

/-- The block partial gradient of a real-valued function on a finite L² product of complete real
inner product spaces is the corresponding coordinate of its ambient gradient. This definition
requires neither finite-dimensionality nor differentiability. -/
abbrev block_partial_gradient
    (i : ι) (f : PiLp (2 : ENNReal) E → ℝ) : PiLp (2 : ENNReal) E → E i :=
  fun x ↦ (∇ f x) i

/-- Canonical insertion of a vector into one block of a finite L² product. -/
abbrev block_single (i : ι) (d : E i) : PiLp (2 : ENNReal) E :=
  @PiLp.single (2 : ENNReal) _ _ (Classical.decEq _) _ i d

/-- Evaluating the block partial gradient gives the corresponding coordinate of the ambient
gradient on the finite L² product of complete real inner product spaces. -/
@[simp] theorem block_partial_gradient_eq_gradient
    (f : PiLp (2 : ENNReal) E → ℝ) (x : PiLp (2 : ENNReal) E) (i : ι) :
    block_partial_gradient i f x = (∇ f x) i :=
  rfl

/-- The ambient gradient on a finite L² product of complete real inner product spaces is the
family of its block partial gradients. -/
theorem gradient_eq_block_partial_gradient
    (f : PiLp (2 : ENNReal) E → ℝ) (x : PiLp (2 : ENNReal) E) :
    ∇ f x = fun i ↦ block_partial_gradient i f x :=
  rfl

/-- Composing the ambient dual functional with a coordinate insertion yields the dual functional induced by that coordinate. -/
lemma toDual_comp_block_single_eq_block_toDual
    [DecidableEq ι] (i : ι) (v : PiLp (2 : ENNReal) E) :
    (InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) E) v).comp
        (((PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.single ℝ E i)) =
      InnerProductSpace.toDualMap ℝ (E i) (v i) := by
  ext d
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDualMap_apply_apply]
  change inner ℝ v (WithLp.toLp (2 : ENNReal) (Pi.single i d)) = inner ℝ (v i) d
  rw [PiLp.toLp_single, PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

namespace PiLp

/-- The continuous linear inclusion of one block into the finite ℓ² product sends every other
coordinate to zero. -/
private def blockSingle {I : Type v} [DecidableEq I] {G : I → Type u}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (i : I) : G i →L[ℝ] PiLp 2 G :=
  (PiLp.continuousLinearEquiv 2 ℝ G).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ G i)

/-- The continuous linear inclusion sends a vector to its `PiLp.single` tuple. -/
private lemma blockSingle_apply {I : Type v} [DecidableEq I] {G : I → Type u}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (i : I) (direction : G i) :
    blockSingle i direction = PiLp.single 2 i direction := by
  change WithLp.toLp 2 (Pi.single i direction) = _
  exact PiLp.toLp_single 2 i direction

section

variable {q : ℕ} {F : Fin (q + 1) → Type u}
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

/-- Insertion into fixed blocks translates the single-block inclusion by the tuple with zero in
the active block. -/
private lemma insertNth_eq_add_blockSingle (i : Fin (q + 1))
    (frozen : (j : Fin q) → F (i.succAbove j)) (value : F i) :
    WithLp.toLp 2 (i.insertNth value frozen) =
      WithLp.toLp 2 (i.insertNth 0 frozen) + blockSingle i value := by
  rw [blockSingle_apply]
  refine PiLp.ext (i.succAboveCases ?_ ?_)
  · simp only [PiLp.add_apply, Fin.insertNth_apply_same,
      PiLp.single_eq_same, zero_add]
  · intro j
    simp only [PiLp.add_apply, Fin.insertNth_apply_succAbove,
      PiLp.single_eq_of_ne 2 (Fin.succAbove_ne i j), add_zero]

/-- The derivative of a frozen block slice through a point is the joint derivative at that point
restricted to directions in the active block. -/
private lemma hasFDerivAt_blockSlice {coupling : PiLp 2 F → ℝ} {point : PiLp 2 F}
    {derivative : PiLp 2 F →L[ℝ] ℝ} (i : Fin (q + 1))
    (hDeriv : HasFDerivAt coupling derivative point) :
    HasFDerivAt (PALM.blockSlice coupling i (i.removeNth point.ofLp))
      (derivative.comp (blockSingle i)) (point i) := by
  let frozen := i.removeNth point.ofLp
  let insert : F i → PiLp 2 F := fun value ↦ WithLp.toLp 2 (i.insertNth value frozen)
  let inclusion := blockSingle (G := F) i
  -- The affine insertion has the same derivative as its linear part.
  have hAffine : insert = fun value ↦ insert 0 + inclusion value := by
    funext value
    exact insertNth_eq_add_blockSingle i frozen value
  have hInsert : HasFDerivAt insert inclusion (point i) := by
    rw [hAffine]
    exact inclusion.hasFDerivAt.const_add _
  -- Reinserting the original active coordinate gives the base point for the chain rule.
  have hPoint : insert (point i) = point :=
    (congrArg (WithLp.toLp 2) (Fin.insertNth_self_removeNth i point.ofLp)).trans
      (WithLp.toLp_ofLp 2 point)
  have hAtInsert : HasFDerivAt coupling derivative (insert (point i)) := hPoint.symm ▸ hDeriv
  have hSlice : coupling ∘ insert = PALM.blockSlice coupling i frozen :=
    funext fun value ↦ (PALM.blockSlice_apply coupling i frozen value).symm
  simpa only [hSlice] using hAtInsert.comp (point i) hInsert

end

/-- Pairing with a direction supported in one block reads off the inner product in that block. -/
private lemma inner_blockSingle_right [DecidableEq ι]
    (point : PiLp 2 E) (i : ι) (direction : E i) :
    inner ℝ point (blockSingle i direction) = inner ℝ (point i) direction := by
  have hDual := congrArg (fun map : E i →L[ℝ] ℝ ↦ map direction)
    (toDual_comp_block_single_eq_block_toDual i point)
  simpa only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDualMap_apply_apply,
    blockSingle] using hDual

/-- At a point of differentiability of a real-valued function on a finite ℓ² product of complete
real inner product spaces, the `i`th component of the joint gradient equals the gradient of the
slice with all other blocks fixed, evaluated at the original `i`th coordinate. -/
theorem gradient_apply_blockSlice {q : ℕ} {F : Fin (q + 1) → Type u}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] (coupling : PiLp 2 F → ℝ) (point : PiLp 2 F)
    (i : Fin (q + 1)) (hDiff : DifferentiableAt ℝ coupling point) :
    gradient coupling point i =
      gradient (PALM.blockSlice coupling i (i.removeNth point.ofLp)) (point i) := by
  -- Both gradients pair with each block direction as the same restricted derivative.
  have hSlice := hasFDerivAt_blockSlice i hDiff.hasFDerivAt
  refine ext_inner_right ℝ ?_
  intro direction
  calc
    _ = inner ℝ (gradient coupling point) (blockSingle i direction) :=
      (inner_blockSingle_right (gradient coupling point) i direction).symm
    _ = fderiv ℝ coupling point (blockSingle i direction) := inner_gradient_left
    _ = _ := by
      rw [inner_gradient_left, hSlice.fderiv, ContinuousLinearMap.comp_apply]

end PiLp
