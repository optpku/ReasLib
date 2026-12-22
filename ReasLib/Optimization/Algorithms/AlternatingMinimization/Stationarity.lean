/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.CoordinateUpdate
public import ReasLib.Optimization.Algorithms.AlternatingMinimization.CoordinatewiseMinimum
public import ReasLib.Optimization.Algorithms.AlternatingMinimization.CompositeConvergence
public import ReasLib.Optimization.Problems.AlternatingMinimization
public import ReasLib.Optimization.Algorithms.ProximalGradient.BlockStationarity
import ReasLib.Optimization.Algorithms.AlternatingMinimization.CompositeDecomposition
import ReasLib.Analysis.Convex.CompositeObjective
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Stationarity of composite alternating minimization

At a coordinatewise minimum of a smooth term plus separable penalties,
each negative block gradient lies in the corresponding penalty
subdifferential under the composite model assumptions. Combining the
block inclusions gives stationarity in the product space. The
cluster-point theorem applies this criterion to feasible composite
alternating-minimization trajectories under its convergence hypotheses.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

public section

open scoped BigOperators Gradient

noncomputable section

universe v

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [FiniteDimensional ℝ ((i : Fin p) → Ei i)]
variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}

-- Local instance justification (noncanonical choice): raw-tuple derivatives use the transported ℓ² seminorm.
local instance (priority := 2000) alternatingStationarityRawTupleSeminormedAddCommGroup
    : SeminormedAddCommGroup ((i : Fin p) → Ei i) :=
  rawTupleNormedAddCommGroup.toSeminormedAddCommGroup

-- Local instance justification (noncanonical choice): the gradient uses the transported ℓ² norm and pairing.
attribute [local instance 2000] rawTupleNormedAddCommGroup rawTupleNormedSpace
  rawTupleInnerProductSpace rawTupleCompleteSpace

omit [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in
/-- A coordinatewise minimum of a composite model lies in the effective domain of its
block-separable penalty because the smooth term avoids bottom. -/
private lemma memEffectiveDomainSeparableSum_of_coordinatewiseMinimum
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    {xStar : (i : Fin p) → Ei i}
    (hcoord : is_coordinatewise_minimum (f + separableSum g) xStar) :
    xStar ∈ effective_domain (separableSum g) := by
  -- A `⊤` value of the separable term would force the composite objective to be `⊤` as well.
  refine mem_effective_domain.mpr <| lt_top_iff_ne_top.mpr ?_
  intro hxStar_top
  have hF_top : (f + separableSum g) xStar = ⊤ := by
    rw [Pi.add_apply, hxStar_top]
    simpa using EReal.add_top_of_ne_bot (hmodel.f_ne_bot xStar)
  exact (lt_top_iff_ne_top.mp (mem_effective_domain.mp hcoord.mem_effective_domain)) hF_top

/-- At zero displacement, the derivative of the smooth block slice is the Riesz functional
of the ambient gradient coordinate at the base point. -/
private lemma blockCoordinateSlice_hasFDerivAt_ambientGradient
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    (x : (i : Fin p) → Ei i)
    (hx : x ∈ interior (effective_domain f))
    (i : Fin p) :
    HasFDerivAt
      (block_coordinate_slice f x i)
      (InnerProductSpace.toDualMap ℝ (Ei i) ((∇ (fun z : (j : Fin p) → Ei j ↦ (f z).toReal) x) i))
      0 := by
  have hshift :
      HasFDerivAt
        (fun d : Ei i ↦ x i + d)
        (ContinuousLinearMap.id ℝ (Ei i))
        0 := by
    -- Translate the displacement variable `d` back to the coordinate variable `y = x_i + d`.
    simpa [add_comm] using (hasFDerivAt_id (0 : Ei i)).const_add (x i)
  have hcoordAtShift :
      HasFDerivAt
        (fun y : Ei i ↦ (f (Function.update x i y)).toReal)
        (InnerProductSpace.toDualMap ℝ (Ei i) ((∇ (fun z : (j : Fin p) → Ei j ↦ (f z).toReal) x) i))
        (x i + 0) := by
    have hdiff := (hmodel.f_toReal_differentiableOn_interior_effective_domain x hx).differentiableAt
      (isOpen_interior.mem_nhds hx)
    simpa only [add_zero] using hdiff.hasFDerivAt_coordinateUpdate i
  have hcoord :
      HasFDerivAt
        (fun d : Ei i ↦ (f (Function.update x i (x i + d))).toReal)
        (InnerProductSpace.toDualMap ℝ (Ei i) ((∇ (fun z : (j : Fin p) → Ei j ↦ (f z).toReal) x) i))
        0 := by
    -- Compose the coordinate-update derivative with the translation `d ↦ d + x_i`.
    simpa [Function.comp] using! hcoordAtShift.comp 0 hshift
  have hslice :
      block_coordinate_slice f x i =
        fun d : Ei i ↦ (f (Function.update x i (x i + d))).toReal := by
    funext d
    simp [block_coordinate_slice_apply, block_coordinate_update_eq_update, add_comm]
  -- Express the displacement slice as a translated coordinate update.
  rw [hslice]
  exact hcoord

omit [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in
/-- Replacing a block of a feasible tuple by another feasible block value gives an interior
finite-domain point of the resulting smooth one-block slice. -/
private lemma memInteriorFiniteDomain_updateSlice_of_mem_effectiveDomain
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    {xStar : (i : Fin p) → Ei i}
    (hxSep : xStar ∈ effective_domain (separableSum g))
    (i : Fin p)
    {yi : Ei i}
    (hyi : yi ∈ effective_domain (g i)) :
    yi ∈ interior (finite_domain (fun y : Ei i ↦ f (Function.update xStar i y))) := by
  classical
  let φ : Ei i → ((j : Fin p) → Ei j) := Function.update xStar i
  have hφ :
      Continuous φ := by
    exact continuous_iff_continuousAt.mpr
      (fun y ↦ (hasFDerivAt_update (𝕜 := ℝ) xStar (i := i) y).continuousAt)
  have hyUpdateSep :
      Function.update xStar i yi ∈ effective_domain (separableSum g) := by
    simpa only [block_coordinate_update_eq_update_target] using
      block_coordinate_update_mem_effective_domain_separableSum hmodel.g_proper hxSep hyi
  have hyUpdateInt :
      Function.update xStar i yi ∈ interior (effective_domain f) :=
    hmodel.g_effective_domain_subset_interior_f_effective_domain hyUpdateSep
  have hpull :
      yi ∈ interior (φ ⁻¹' effective_domain f) := by
    have hpre : yi ∈ φ ⁻¹' interior (effective_domain f) := hyUpdateInt
    exact preimage_interior_subset_interior_preimage hφ hpre
  -- Properness of `f` identifies the finite domain of the update slice with its effective domain.
  simpa [φ, effective_domain,
    finite_domain_eq_effective_domain
      (f := fun y : Ei i ↦ f (Function.update xStar i y))
      (fun y ↦ hmodel.f_ne_bot (Function.update xStar i y))] using hpull

-- Local instance justification (noncanonical choice): block optimality uses finite dimensionality inherited from the ambient tuple.
attribute [local instance 2000] blockFiniteDimensional

/-- At a coordinatewise minimum `xStar` of `f + separableSum g` satisfying
`IsAlternatingMinimizationCompositeModel f g`, the negative ambient ℓ² gradient coordinate
of the real-valued part of `f` lies in the Euclidean subdifferential of `g i` at `xStar i`
for each block `i`. The fixed-base block minimum reduces to the one-block smooth-plus-convex
objective by cancelling its finite inactive penalty. -/
theorem neg_gradient_mem_block_subdifferential_of_coord_min
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    {xStar : (i : Fin p) → Ei i}
    (hcoord : is_coordinatewise_minimum (f + separableSum g) xStar) :
    ∀ i : Fin p,
      -((∇ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) xStar) i) ∈
        euclideanSubdifferential (g i) (xStar i) := by
  intro i
  have hxSep :
      xStar ∈ effective_domain (separableSum g) :=
    memEffectiveDomainSeparableSum_of_coordinatewiseMinimum hmodel hcoord
  have hxInterior :
      xStar ∈ interior (effective_domain f) :=
    hmodel.g_effective_domain_subset_interior_f_effective_domain hxSep
  have hxBlock :
      xStar i ∈ effective_domain (g i) := by
    simpa using
      block_mem_effective_domain_of_mem_separableSum_effective_domain
        g
        hmodel.g_proper
        hxSep
        i
  have hinactive_ne_bot :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then xStar j else xStar j)) ≠ ⊥ := by
    simpa using
      EReal.finset_sum_ne_bot
        (Finset.univ.erase i)
        (fun j ↦ g j (xStar j))
        (fun j _ ↦ (hmodel.g_proper j).ne_bot (xStar j))
  have hactive_ne_bot :
      alternating_minimization_composite_block_objective f g xStar xStar i (xStar i) ≠ ⊥ := by
    -- At the current block value, both the smooth term and the active penalty are finite below.
    simpa [alternating_minimization_composite_block_objective,
      alternating_minimization_block_objective_base_apply] using
      ((EReal.add_ne_bot_iff : f xStar + g i (xStar i) ≠ ⊥ ↔
          f xStar ≠ ⊥ ∧ g i (xStar i) ≠ ⊥).2
        ⟨hmodel.f_ne_bot xStar, (hmodel.g_proper i).ne_bot (xStar i)⟩)
  have hinactive :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then xStar j else xStar j)) =
        (((∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then xStar j else xStar j)).toReal : ℝ) :
          EReal) := by
    -- The frozen inactive penalty is a finite constant.
    refine
      inactive_penalty_eq_coe_toReal_of_block_effective_domain
        (f := f)
        (g := g)
        (xk := xStar)
        (xNext := xStar)
        (i := i)
        hinactive_ne_bot
        hactive_ne_bot
        ?_
    simpa using hcoord.mem_effective_domain
  have hminBlock :
      IsMinOn
        (alternating_minimization_composite_block_objective f g xStar xStar i)
        Set.univ
        (xStar i) := by
    -- Cancel the finite inactive penalty from the full block minimization problem.
    exact
      (block_objective_minimizer_iff
        (f := f)
        (g := g)
        (xk := xStar)
        (xNext := xStar)
        (i := i)
        hinactive
        (xStar i)).1
        (hcoord.isMinOn i)
  have hfBlockProper :
      IsProperExtendedRealFunction (alternating_minimization_block_objective f xStar xStar i) := by
    refine
      { ne_bot := ?_, effective_domain_nonempty := ?_ }
    · intro y
      simpa [alternating_minimization_block_objective_base_apply] using
        hmodel.f_ne_bot (Function.update xStar i y)
    · refine ⟨xStar i, ?_⟩
      simpa [alternating_minimization_block_objective_base_apply] using interior_subset hxInterior
  have hdomBlock :
      effective_domain (g i) ⊆
        interior (finite_domain (alternating_minimization_block_objective f xStar xStar i)) := by
    have hblockEq :
        alternating_minimization_block_objective f xStar xStar i =
          fun y : Ei i ↦ f (Function.update xStar i y) := by
      funext y
      simp
    intro yi hyi
    -- Pull back the ambient interior-domain condition through the coordinate-update map.
    rw [hblockEq]
    exact
      memInteriorFiniteDomain_updateSlice_of_mem_effectiveDomain
        hmodel
        hxSep
        i
        hyi
  have hdiff := (hmodel.f_toReal_differentiableOn_interior_effective_domain xStar
    hxInterior).differentiableAt (isOpen_interior.mem_nhds hxInterior)
  have hupdate := hdiff.hasFDerivAt_coordinateUpdate i
  have hdiffBlock :
      is_differentiable_at (alternating_minimization_block_objective f xStar xStar i) (xStar i) := by
    refine ⟨hdomBlock hxBlock, ?_⟩
    -- The ambient derivative restriction gives differentiability of the one-block smooth slice.
    simpa [alternating_minimization_block_objective_base_apply] using
      hupdate.differentiableAt
  have hlocal :
      IsLocalMin
        (alternating_minimization_composite_block_objective f g xStar xStar i)
        (xStar i) :=
    hminBlock.isLocalMin (by simp)
  have hstationary :
      is_stationary_point
        (alternating_minimization_block_objective f xStar xStar i)
        (g i)
        (xStar i) :=
    is_stationary_point_of_isLocalMin
      hfBlockProper
      (hmodel.g_proper i)
      (hmodel.g_convex i)
      hdomBlock
      hxBlock
      hdiffBlock
      hlocal
  rw [is_stationary_point_iff] at hstationary
  rw [mem_euclideanSubdifferential_iff]
  simpa [alternating_minimization_block_objective_base_apply,
    hupdate.fderiv] using! hstationary.2

/-- Under the regularity hypotheses of `IsAlternatingMinimizationCompositeModel f g`, every
coordinatewise minimum of `f + separableSum g` is stationary for this composite objective
in the transported ℓ² geometry. The block subdifferential conditions combine to give the
ambient stationarity condition. -/
theorem is_stationary_point_of_coordinatewise_minimum
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    {xStar : (i : Fin p) → Ei i}
    (hcoord : is_coordinatewise_minimum (f + separableSum g) xStar) :
    is_stationary_point f (separableSum g) xStar := by
  -- Apply the stationarity criterion using the gradient of each displacement slice.
  exact
    (BlockStationarity.iff_coordinatewise
      hmodel.f_proper
      hmodel.g_proper
      hmodel.g_closed
      hmodel.g_convex
      hmodel.f_closed
      hmodel.f_effective_domain_convex
      hmodel.g_effective_domain_subset_interior_f_effective_domain
      hmodel.f_toReal_differentiableOn_interior_effective_domain
      (fun i {x} hx ↦ blockCoordinateSlice_hasFDerivAt_ambientGradient hmodel x hx i)
      xStar).2
      (neg_gradient_mem_block_subdifferential_of_coord_min
        hmodel
        hcoord)

open Filter

/-- In the transported ℓ² geometry, every cluster point of a feasible composite alternating-
minimization sequence is stationary for `f + separableSum g` when real sublevels are bounded
and the fixed-base block argmin sets at feasible bases are subsingleton. Finite dimensionality
is assumed for the ambient tuple space. -/
theorem alternating_minimization_composite_cluster_point_is_stationary
    (f : ((i : Fin p) → Ei i) → EReal)
    (g : (i : Fin p) → Ei i → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hunique :
      ∀ xBar ∈ effective_domain (f + separableSum g), ∀ i : Fin p,
        Set.Subsingleton (alternating_minimization_argmin (f + separableSum g) xBar i))
    (hlevel :
      ∀ α : ℝ, Bornology.IsBounded {y | (f + separableSum g) y ≤ (α : EReal)})
    (hx0 : x 0 ∈ effective_domain (f + separableSum g))
    (hstep : ∀ k : ℕ, IsAlternatingMinimizationCompositeStep f g (x k) (x (k + 1)))
    (xBar : (i : Fin p) → Ei i)
    (hxBar : MapClusterPt xBar atTop x) :
    is_stationary_point f (separableSum g) xBar := by
  have hmodel : IsAlternatingMinimizationCompositeModel f g :=
    (hstep 0).toIsAlternatingMinimizationCompositeModel
  have hcoord :
      is_coordinatewise_minimum (f + separableSum g) xBar :=
    alternating_minimization_composite_cluster_point_coordinatewise_minimum
      f g x
      hunique
      hlevel
      hx0
      hstep
      xBar
      hxBar
  exact is_stationary_point_of_coordinatewise_minimum (f := f) (g := g) hmodel hcoord

end
