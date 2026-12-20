/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Compactness.Image
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Critical points along projection fibers

On a subset of a compact set, suppose a continuous barrier is positive on
the subset and zero on its complement in the compact set. Each nonempty
projection fiber has a barrier maximizer in the subset. When every vector in
the kernel of the projection derivative is realized by a differentiable curve
in the fiber, Fermat's rule forces the derivative of the barrier to vanish on
that kernel. The locus of such critical points has the same projection image
as the subset.

On an open subset, an invertible strict derivative of the product coordinate
map provides the required fiber curves by the inverse function theorem.
-/

public section

open Set Filter
open scoped Topology

/-- If every direction in the kernel of the projection
derivative is realized by a curve in the fiber, the vertical critical locus has
the same image as the original piece. -/
lemma ReasLib.image_eq_image_fiber_critical_of_curves {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K S : Set E} {project : E → F} {barrier : E → ℝ}
    (hK : IsCompact K) (hSK : S ⊆ K) (hProject : ContinuousOn project K)
    (hBarrier : ContinuousOn barrier K) (hPos : ∀ x ∈ S, 0 < barrier x)
    (hZero : ∀ x ∈ K \ S, barrier x = 0) (hDiff : ∀ x ∈ S, DifferentiableAt ℝ barrier x)
    (hLift : ∀ x ∈ S, ∀ v, fderiv ℝ project x v = 0 →
      ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ v 0 ∧
        ∀ᶠ t in 𝓝 0, γ t ∈ S ∧ project (γ t) = project x) :
    project '' S = project '' {x ∈ S | ∀ v, fderiv ℝ project x v = 0 → fderiv ℝ barrier x v = 0} := by
  refine Subset.antisymm ?_ (image_mono fun _ hx ↦ hx.1)
  -- Every image point has a representative maximizing the barrier on its fiber.
  rw [IsCompact.image_eq_image_fiber_maximizers hK hSK hProject hBarrier hPos hZero]
  refine image_mono fun x hx ↦ ⟨hx.1, ?_⟩
  intro v hKernel
  obtain ⟨γ, hBase, hDeriv, hFiber⟩ := hLift x hx.1 v hKernel
  -- Restrict the barrier to a curve in the fiber and apply Fermat's rule there.
  have hMax : IsLocalMax (barrier ∘ γ) 0 := hFiber.mono fun t ht ↦ by
    simpa only [Function.comp_apply, hBase] using hx.2 (γ t) ht.1 ht.2
  have hBarrierDiff : HasFDerivAt barrier (fderiv ℝ barrier x) (γ 0) :=
    hBase.symm ▸ (hDiff x hx.1).hasFDerivAt
  exact hMax.hasDerivAt_eq_zero (hBarrierDiff.comp_hasDerivAt 0 hDeriv)

/-- Invertible product coordinates lift each vertical tangent
vector to a differentiable curve in the projection fiber. -/
lemma ReasLib.exists_fiber_curve_of_strictFDerivAt_prod {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {project : E → F} {free : E → G} {S : Set E} {x v : E} {A : E ≃L[ℝ] F × G}
    (hS : S ∈ 𝓝 x)
    (hCoord : HasStrictFDerivAt (fun z ↦ (project z, free z)) (A : E →L[ℝ] F × G) x)
    (hKernel : fderiv ℝ project x v = 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 0, γ t ∈ S ∧ project (γ t) = project x := by
  -- An affine line in the product coordinates has constant first coordinate.
  let coords (z : E) := (project z, free z)
  let line (t : ℝ) := coords x + t • A v
  have hFst : (A v).1 = 0 := by
    have hDeriv := hCoord.hasFDerivAt.fst.fderiv
    have hApply := congrArg (fun L : E →L[ℝ] F ↦ L v) hDeriv
    exact hApply.symm.trans hKernel
  have hLine : HasDerivAt line (A v) 0 := by
    simpa only [line, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (A v)).const_add (coords x)
  have hLineZero : line 0 = coords x := by simp only [line, zero_smul, add_zero]
  have hLineLim : Tendsto line (𝓝 0) (𝓝 (coords x)) := hLineZero ▸ hLine.continuousAt
  -- Pull the line back by the local inverse and differentiate at its base point.
  let invCoords := hCoord.localInverse coords A x
  have hInvDiff : HasFDerivAt invCoords (A.symm : F × G →L[ℝ] E) (line 0) :=
    hLineZero.symm ▸ hCoord.to_localInverse.hasFDerivAt
  have hBase : invCoords (line 0) = x := hLineZero.symm ▸ hCoord.localInverse_apply_image
  have hDeriv : HasDerivAt (invCoords ∘ line) v 0 := by
    simpa only [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] using
      hInvDiff.comp_hasDerivAt 0 hLine
  refine ⟨invCoords ∘ line, hBase, hDeriv, ?_⟩
  have hMem : ∀ᶠ t in 𝓝 0, invCoords (line t) ∈ S :=
    (hCoord.localInverse_tendsto.comp hLineLim).eventually hS
  refine (hMem.and (hLineLim.eventually hCoord.eventually_right_inverse)).mono fun t ht ↦ ⟨ht.1, ?_⟩
  calc
    project (invCoords (line t)) = (line t).1 := congrArg Prod.fst ht.2
    _ = project x := by simp only [line, Prod.fst_add, Prod.smul_fst, hFst, smul_zero, add_zero, coords]

/-- On an open piece with nonsingular product coordinates,
cutting by vertical criticality preserves the projection image. -/
lemma ReasLib.image_eq_image_fiber_critical_of_coordinates {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K S : Set E} {project : E → F} (free : E → G) {barrier : E → ℝ}
    (hK : IsCompact K) (hSK : S ⊆ K) (hOpen : IsOpen S) (hProject : ContinuousOn project K)
    (hBarrier : ContinuousOn barrier K) (hPos : ∀ x ∈ S, 0 < barrier x)
    (hZero : ∀ x ∈ K \ S, barrier x = 0) (hDiff : ∀ x ∈ S, DifferentiableAt ℝ barrier x)
    (hCoords : ∀ x ∈ S, ∃ A : E ≃L[ℝ] F × G,
      HasStrictFDerivAt (fun z ↦ (project z, free z)) (A : E →L[ℝ] F × G) x) :
    project '' S = project '' {x ∈ S | ∀ v, fderiv ℝ project x v = 0 → fderiv ℝ barrier x v = 0} := by
  -- Realize the vertical directions in the fiber before applying the maximizer argument.
  refine ReasLib.image_eq_image_fiber_critical_of_curves hK hSK hProject hBarrier hPos hZero hDiff ?_
  intro x hx v hv
  obtain ⟨A, hA⟩ := hCoords x hx
  exact ReasLib.exists_fiber_curve_of_strictFDerivAt_prod (hOpen.mem_nhds hx) hA hv
