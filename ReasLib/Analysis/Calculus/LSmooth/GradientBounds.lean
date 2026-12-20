/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import ReasLib.Analysis.Calculus.Gradient.ProdL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Lipschitz gradient bounds on slices and bounded sets

This module formulates Lipschitz gradient conditions for families of slices
and for individual functions on bounded sets. Twice continuously
differentiable functions on proper real Hilbert spaces satisfy the
bounded-set condition.

On a product, bounds for the joint gradient on ℓ² boxes give the same bounds
for gradients of slices obtained by fixing a coordinate. For a bounded
sequence of sample points of a twice continuously differentiable Euclidean
coupling, one constant controls both families of sampled slices on the
closures of the respective coordinate ranges.
-/

public section

namespace ReasLib

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Each slice of `family` is C¹ and has a globally Lipschitz gradient with its
specified modulus `L i`. -/
@[expose] def SliceHasLipschitzGradient {ι : Type v}
    (family : ι → E → ℝ) (L : ι → NNReal) : Prop :=
  ∀ i, ContDiff ℝ 1 (family i) ∧ LipschitzWith (L i) (gradient (family i))

/-- The slice-wise Lipschitz condition is equivalent to C¹ regularity and the gradient
norm inequality with the specified modulus on every slice. -/
theorem sliceHasLipschitzGradient_iff {ι : Type v} (family : ι → E → ℝ) (L : ι → NNReal) :
    SliceHasLipschitzGradient family L ↔
      ∀ i, ContDiff ℝ 1 (family i) ∧ ∀ x₁ x₂,
        ‖gradient (family i) x₁ - gradient (family i) x₂‖ ≤ (L i : ℝ) * ‖x₁ - x₂‖ := by
  -- Express the Lipschitz bound in norm form, leaving slice regularity unchanged.
  simp only [SliceHasLipschitzGradient, lipschitzWith_iff_dist_le_mul, dist_eq_norm]

/-- Flooring every modulus `L i` by `μ` preserves the C¹ regularity and global
gradient Lipschitz estimate of each slice. -/
theorem SliceHasLipschitzGradient.max {ι : Type v}
    (family : ι → E → ℝ) (L : ι → NNReal) (hL : SliceHasLipschitzGradient family L)
    (μ : NNReal) :
    SliceHasLipschitzGradient family (fun i ↦ max (L i) μ) := by
  -- The slice is unchanged; only the constant in its gradient estimate grows.
  intro i
  obtain ⟨hSmooth, hLip⟩ := hL i
  exact ⟨hSmooth, hLip.weaken (le_max_left _ _)⟩

/-- The function `F` is differentiable everywhere, and on every bounded set its gradient
is Lipschitz with some positive constant. -/
@[expose] def HasLipschitzGradientOnBounded (F : E → ℝ) : Prop :=
  Differentiable ℝ F ∧ ∀ B : Set E, Bornology.IsBounded B →
    ∃ M : NNReal, 0 < M ∧ LipschitzOnWith M (gradient F) B

/-- Every bounded set admits a positive Lipschitz constant for the gradient of `F` under
the bounded-set gradient condition. -/
theorem HasLipschitzGradientOnBounded.on {F : E → ℝ} (hF : HasLipschitzGradientOnBounded F)
    {B : Set E} (hB : Bornology.IsBounded B) :
    ∃ M : NNReal, 0 < M ∧ LipschitzOnWith M (gradient F) B := by
  exact hF.2 B hB

/-- A C² function `F` on a proper real Hilbert space is differentiable everywhere,
and on each bounded set its gradient is Lipschitz with some positive constant. -/
theorem HasLipschitzGradientOnBounded.of_contDiff [ProperSpace E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) : HasLipschitzGradientOnBounded F := by
  have hGradient : ContDiff ℝ 1 (gradient F) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hF.fderiv_right le_rfl)
  have hTwo : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hOne : (1 : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨hF.differentiable hTwo, fun S hS ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hS
  have hContinuous : Continuous (fun p ↦ ‖fderiv ℝ (gradient F) p‖₊) :=
    (hGradient.continuous_fderiv hOne).nnnorm
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : E) R).bddAbove_image hContinuous.continuousOn
  have hDifferentiable := hGradient.differentiable hOne
  refine ⟨M + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one, ?_⟩
  refine (Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun p _ ↦ hDifferentiable p) ?_ (convex_closedBall (0 : E) R)).mono hR
  exact fun p hp ↦ (hM ⟨p, hp, rfl⟩).trans (le_add_of_nonneg_right zero_le_one)

/-- Every bounded subset of an ℓ² product is contained in the `WithLp.toLp 2` image
of a bounded box in the ordinary product. -/
private lemma existsBoundedBoxCover {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {S : Set (WithLp 2 (E × F))} (hS : Bornology.IsBounded S) :
    ∃ (B₁ : Set E) (B₂ : Set F),
      Bornology.IsBounded (B₁ ×ˢ B₂) ∧ S ⊆ WithLp.toLp 2 '' (B₁ ×ˢ B₂) := by
  -- Take the coordinate projections of the bounded image in the ordinary product.
  let T := WithLp.ofLp '' S
  have hT : Bornology.IsBounded T := (WithLp.prod_lipschitzWith_ofLp 2 E F).isBounded_image hS
  refine ⟨Prod.fst '' T, Prod.snd '' T, hT.image_fst.prod hT.image_snd, ?_⟩
  -- Each point belongs to the box of its projections and lifts back to itself.
  intro point hpoint
  have hmem : WithLp.ofLp point ∈ T := Set.mem_image_of_mem _ hpoint
  exact ⟨WithLp.ofLp point, Set.subset_fst_image_prod_snd_image hmem, WithLp.toLp_ofLp 2 point⟩

/-- For a C¹ function `H` on the product of two complete real inner product spaces, the
joint gradient in the ℓ² product norm is Lipschitz on every bounded set if and only if
it is Lipschitz on the image of every bounded box, with a positive constant allowed
to depend on the box. -/
theorem HasLipschitzGradientOnBounded.iff_boxes {F : Type v}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (H : E × F → ℝ) (hH : ContDiff ℝ 1 H) :
    HasLipschitzGradientOnBounded (H ∘ (WithLp.ofLp : WithLp 2 (E × F) → E × F)) ↔
      ∀ (B₁ : Set E) (B₂ : Set F), Bornology.IsBounded (B₁ ×ˢ B₂) →
        ∃ M : NNReal, 0 < M ∧
          LipschitzOnWith M (gradient (H ∘ WithLp.ofLp)) (WithLp.toLp 2 '' (B₁ ×ˢ B₂)) := by
  constructor
  · -- A bounded box has bounded image in the ℓ² product.
    intro hGrad B₁ B₂ hBox
    exact hGrad.on ((WithLp.prod_lipschitzWith_toLp 2 E F).isBounded_image hBox)
  · intro hBoxes
    constructor
    · -- Changing the product norm uses the canonical continuous linear equivalence.
      exact hH.differentiable_one.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap.differentiable
    · -- Restrict the estimate on a covering box without changing the constant.
      intro S hS
      obtain ⟨B₁, B₂, hBox, hSubset⟩ := existsBoundedBoxCover hS
      obtain ⟨M, hM, hLip⟩ := hBoxes B₁ B₂ hBox
      exact ⟨M, hM, hLip.mono hSubset⟩

/-- A C² coupling on an ordinary product of two Euclidean spaces has a Lipschitz
joint gradient on every bounded set when lifted to the ℓ² product norm. -/
theorem HasLipschitzGradientOnBounded.of_contDiff_prod {n m : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hH : ContDiff ℝ 2 H) :
    HasLipschitzGradientOnBounded (H ∘ (WithLp.ofLp :
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → _)) := by
  let forget := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  exact ReasLib.HasLipschitzGradientOnBounded.of_contDiff (hH.comp forget.contDiff)

/-- If `H` is differentiable at each point of a product set, a Lipschitz estimate
for the joint gradient on its ℓ² lift gives the same constant for every
frozen-coordinate gradient on the corresponding factor set. -/
theorem lipschitzOnWith_slice_gradients {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {H : E₁ × E₂ → ℝ}
    {S : Set (E₁)} {T : Set (E₂)}
    {M : NNReal} (hDiff : ∀ p ∈ S ×ˢ T, DifferentiableAt ℝ H p)
    (hJoint : LipschitzOnWith M (gradient (H ∘ WithLp.ofLp))
      (WithLp.toLp 2 '' (S ×ˢ T))) :
    (∀ y ∈ T, LipschitzOnWith M (gradient (fun x ↦ H (x, y))) S) ∧
    (∀ x ∈ S, LipschitzOnWith M (gradient (fun y ↦ H (x, y))) T) := by
  -- Each output projection is nonexpanding, and fixing one input coordinate preserves distance.
  constructor
  · intro y hy
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro x₁ hx₁ x₂ hx₂
    have hMem₁ : (x₁, y) ∈ S ×ˢ T := ⟨hx₁, hy⟩
    have hMem₂ : (x₂, y) ∈ S ×ˢ T := ⟨hx₂, hy⟩
    have hDistance : dist (WithLp.toLp 2 (x₁, y)) (WithLp.toLp 2 (x₂, y)) = dist x₁ x₂ := by
      simp only [dist_eq_norm, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_fst]
    calc
      _ ≤ dist (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x₁, y)))
          (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x₂, y))) := by
        simpa only [WithLp.gradient_comp_ofLp_toLp H x₁ y (hDiff _ hMem₁),
          WithLp.gradient_comp_ofLp_toLp H x₂ y (hDiff _ hMem₂), WithLp.toLp_fst] using
          WithLp.dist_fst_le (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x₁, y)))
            (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x₂, y)))
      _ ≤ _ := by
        rw [← hDistance]
        exact LipschitzOnWith.dist_le_mul hJoint _ ⟨_, hMem₁, rfl⟩ _ ⟨_, hMem₂, rfl⟩
  · intro x hx
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro y₁ hy₁ y₂ hy₂
    have hMem₁ : (x, y₁) ∈ S ×ˢ T := ⟨hx, hy₁⟩
    have hMem₂ : (x, y₂) ∈ S ×ˢ T := ⟨hx, hy₂⟩
    have hDistance : dist (WithLp.toLp 2 (x, y₁)) (WithLp.toLp 2 (x, y₂)) = dist y₁ y₂ := by
      simp only [dist_eq_norm, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_snd]
    calc
      _ ≤ dist (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y₁)))
          (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y₂))) := by
        simpa only [WithLp.gradient_comp_ofLp_toLp H x y₁ (hDiff _ hMem₁),
          WithLp.gradient_comp_ofLp_toLp H x y₂ (hDiff _ hMem₂), WithLp.toLp_snd] using
          WithLp.dist_snd_le (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y₁)))
            (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y₂)))
      _ ≤ _ := by
        rw [← hDistance]
        exact LipschitzOnWith.dist_le_mul hJoint _ ⟨_, hMem₁, rfl⟩ _ ⟨_, hMem₂, rfl⟩

/-- Both sampled frozen-coordinate slices of a C² coupling are C¹, independently of
boundedness of the sampled sequence. -/
theorem contDiff_sampled_slices {n m : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hH : ContDiff ℝ 2 H) (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (∀ k, ContDiff ℝ 1 (fun x ↦ H (x, (z k).2))) ∧
    (∀ k, ContDiff ℝ 1 (fun y ↦ H ((z k).1, y))) := by
  -- Compose the C¹ coupling with each inclusion that keeps one coordinate fixed.
  have hC1 : ContDiff ℝ 1 H := hH.of_le one_le_two
  constructor
  · intro k
    exact hC1.comp (contDiff_prodMk_left (z k).2)
  · intro k
    exact hC1.comp (contDiff_prodMk_right (z k).1)

/-- For a C² coupling and a bounded sample sequence, one positive Lipschitz constant
on the product of the coordinate-range closures bounds both families of sampled
gradients on their respective restricted slices. -/
theorem exists_lipschitzOnWith_sampled_slice_gradients {n m : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hH : ContDiff ℝ 2 H)
    (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (hBounded : Bornology.IsBounded (Set.range z)) :
    ∃ M : NNReal, 0 < M ∧ ∀ k,
      LipschitzOnWith M (gradient (fun x ↦ H (x, (z k).2)))
        (closure (Set.range (fun j ↦ (z j).1))) ∧
      LipschitzOnWith M (gradient (fun y ↦ H ((z k).1, y)))
        (closure (Set.range (fun j ↦ (z j).2))) := by
  -- The two projected closures give a bounded box containing the mixed coordinate pairs.
  have hFirst : Bornology.IsBounded (closure (Set.range (fun k ↦ (z k).1))) := by
    rw [Set.range_comp' Prod.fst]
    exact hBounded.image_fst.closure
  have hSecond : Bornology.IsBounded (closure (Set.range (fun k ↦ (z k).2))) := by
    rw [Set.range_comp' Prod.snd]
    exact hBounded.image_snd.closure
  have hLifted := (WithLp.prod_lipschitzWith_toLp 2 _ _).isBounded_image
    (hFirst.prod hSecond)
  -- Take one joint estimate on the ℓ² box and restrict it to both families of slices.
  obtain ⟨M, hM, hJoint⟩ := (HasLipschitzGradientOnBounded.of_contDiff_prod H hH).on hLifted
  have hDiff := hH.differentiable two_ne_zero
  obtain ⟨hLeft, hRight⟩ := lipschitzOnWith_slice_gradients
    (fun p _ ↦ hDiff p) hJoint
  refine ⟨M, hM, fun k ↦ ⟨hLeft (z k).2 ?_, hRight (z k).1 ?_⟩⟩
  · exact subset_closure (Set.mem_range_self k)
  · exact subset_closure (Set.mem_range_self k)

end ReasLib
