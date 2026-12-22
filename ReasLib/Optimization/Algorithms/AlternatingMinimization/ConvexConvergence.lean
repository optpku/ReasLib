/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Stationarity
public import ReasLib.Order.Minimizer
import Mathlib.Data.EReal.BigOperators
import ReasLib.Analysis.Convex.CompositeObjective
import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.Analysis.Convex.Subdifferential
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Optimization.Algorithms.AlternatingMinimization.CompositeDecomposition
import ReasLib.Optimization.Algorithms.AlternatingMinimization.Recovery
import ReasLib.Optimization.Optimality.StationaryPoint

/-!
# Global minimizers from convex alternating minimization

For a smooth convex term plus proper convex separable penalties, a
coordinatewise minimum is a global minimizer. For an exact cyclic trajectory
with bounded real sublevel sets, the cluster-point argument recovers block
optimality by passing through limits of the intermediate sweep states.
The resulting theorems give boundedness of the trajectory and global
optimality of each sequential cluster point.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

public section

noncomputable section

universe u

open Filter
open scoped BigOperators Topology Gradient

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, InnerProductSpace ℝ (Ei i)]
variable [FiniteDimensional ℝ ((i : Fin p) → Ei i)]

-- Local declaration justification: the original raw-tuple metric is transported from PiLp 2.
-- Local instance justification (noncanonical choice): derivatives use the transported ℓ² seminorm.
attribute [local instance 2000] alternatingStationarityRawTupleSeminormedAddCommGroup

-- Local declaration justification: the convergence statements and Riesz comparisons use the transported ℓ² geometry.
-- Local instance justification (noncanonical choice): select the transported ℓ² metric and pairing on raw tuples.
attribute [local instance 2000] rawTupleNormedAddCommGroup rawTupleNormedSpace
  rawTupleInnerProductSpace rawTupleCompleteSpace

variable (f : ((i : Fin p) → Ei i) → ℝ)
variable (g : (i : Fin p) → Ei i → EReal)
variable (x : ℕ → (i : Fin p) → Ei i)

/-- For a real convex smooth term and proper convex block penalties satisfying the composite
model assumptions, every coordinatewise minimum of the composite objective is a global minimum. -/
theorem alternating_minimization_coordinatewise_minimum_is_global_minimizer
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    (hf_convex : ConvexOn ℝ Set.univ f)
    {xStar : (i : Fin p) → Ei i} (hcoord : is_coordinatewise_minimum (f.toEReal + separableSum g) xStar) :
    IsMinOn (f.toEReal + separableSum g) Set.univ xStar := by
  have hxSep :
      xStar ∈ effective_domain (separableSum g) :=
    (effective_domain_toEReal_composite_iff_separableSum f g).mp hcoord.mem_effective_domain
  have hxStarInterior :
      xStar ∈ interior (effective_domain f.toEReal) := by
    simp [effective_domain, Function.toEReal]
  have hdiff : is_differentiable_at f.toEReal xStar := by
    -- The standing composite-model owner already makes the real-valued smooth term
    -- differentiable everywhere on the ambient product space.
    have hdiffReal : DifferentiableAt ℝ f xStar := by
      exact
        (hmodel.f_toReal_differentiableOn_interior_effective_domain xStar
          (by simpa [Function.toEReal] using hxStarInterior)).differentiableAt
          (isOpen_interior.mem_nhds (by simpa [Function.toEReal] using hxStarInterior))
    simpa [is_differentiable_at,
      finite_domain_eq_effective_domain (f := f.toEReal) (fun y ↦ by simp [Function.toEReal])]
      using ⟨hxStarInterior, hdiffReal⟩
  have hstationary :
      is_stationary_point f.toEReal (separableSum g) xStar :=
    is_stationary_point_of_coordinatewise_minimum hmodel hcoord
  exact
    (isMinOn_univ_iff_is_stationary_point
      hmodel.f_proper
      (separableSum_proper g (hf_proper := hmodel.g_proper))
      (separableSum_convex g hmodel.g_proper hmodel.g_convex)
      (by
        simpa [finite_domain_eq_effective_domain (f := f.toEReal) (fun y ↦ by
          simp [Function.toEReal])]
          using hmodel.g_effective_domain_subset_interior_f_effective_domain)
      hxSep
      hdiff
      (Function.toEReal_isConvexFunction hf_convex)).2
      hstationary

/-- For a real convex smooth term satisfying the composite model assumptions with the block
penalties, each coordinatewise minimum belongs to the unconstrained solution set of their sum. -/
theorem alternating_minimization_coordinatewise_minimum_mem_solution_set
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    (hf_convex : ConvexOn ℝ Set.univ f)
    {xStar : (i : Fin p) → Ei i} (hcoord : is_coordinatewise_minimum (f.toEReal + separableSum g) xStar) :
    xStar ∈ unconstrained_problem_solutions (f.toEReal + separableSum g) := by
  rw [mem_unconstrained_problem_solutions_iff]
  exact alternating_minimization_coordinatewise_minimum_is_global_minimizer
    f g hmodel hf_convex hcoord

omit [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in
/-- On `effective_domain (f.toEReal + separableSum g)`, each block penalty value is a real coercion
in `EReal`. -/
private lemma alternatingMinimizationBlockValueEqCoeToReal
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    {z : (i : Fin p) → Ei i} (hz : z ∈ effective_domain (f.toEReal + separableSum g)) (i : Fin p) :
    g i (z i) = ((((g i (z i)).toReal : ℝ)) : EReal) := by
  have hi : z i ∈ effective_domain (g i) :=
    block_mem_effective_domain_of_mem_toEReal_composite f g hmodel.g_proper hz i
  have hi_top : g i (z i) ≠ ⊤ := (mem_effective_domain.mp hi).ne
  have hi_bot : g i (z i) ≠ ⊥ := (hmodel.g_proper i).ne_bot (z i)
  exact (EReal.coe_toReal hi_top hi_bot).symm

-- Local declaration justification: the block Riesz map requires completeness, inherited from ambient finite dimensionality.
-- Local instance justification (noncanonical choice): ambient finite dimensionality supplies completeness for each block.
attribute [local instance] blockCompleteSpace in
/-- Evaluating the ambient dual functional on a singleton block
direction recovers the blockwise pairing on that coordinate. -/
private lemma alternatingMinimizationAmbientToDualApplySingleEqBlock
    (i : Fin p) (v : (j : Fin p) → Ei j) (d : Ei i) :
    (InnerProductSpace.toDualMap ℝ ((j : Fin p) → Ei j) v) (Pi.single i d : (j : Fin p) → Ei j) =
      (InnerProductSpace.toDualMap ℝ (Ei i) (v i)) d := by
  -- Expand the ambient pairing and keep only the active coordinate of the singleton direction.
  rw [rawTupleToDual_apply, InnerProductSpace.toDualMap_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- One stage of the refined prefix-state chain packages the next stage
limit as an explicit block update of the current stage limit, together with the exact block
argmin relation and the preserved objective value. -/
private lemma alternatingMinimizationStageStepLimitPackage
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    (hclosed : LowerSemicontinuous (f.toEReal + separableSum g))
    (hcont : ContinuousOn (f.toEReal + separableSum g) (effective_domain (f.toEReal + separableSum g)))
    (hlevels : ∀ α : ℝ, Bornology.IsBounded {y | (f.toEReal + separableSum g) y ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory (f.toEReal + separableSum g) x)
    {xBar z : (i : Fin p) → Ei i}
    {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hxBar : xBar ∈ effective_domain (f.toEReal + separableSum g))
    (hiter : Tendsto (fun m ↦ x (ψ m)) atTop (𝓝 xBar))
    (hz : z ∈ effective_domain (f.toEReal + separableSum g))
    (hvalue : (f.toEReal + separableSum g) z = (f.toEReal + separableSum g) xBar)
    (l : Fin p)
    (hstage :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) l.1) atTop (𝓝 z)) :
    ∃ ψ' : ℕ → ℕ, ∃ zNext : (i : Fin p) → Ei i, StrictMono ψ' ∧
      Tendsto (fun m ↦ x (ψ' m)) atTop (𝓝 xBar) ∧
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ' m) (l.1 + 1))
        atTop (𝓝 zNext) ∧
      zNext = Function.update z l (zNext l) ∧
      zNext l ∈ alternating_minimization_argmin (f.toEReal + separableSum g) z l ∧
      (f.toEReal + separableSum g) zNext = (f.toEReal + separableSum g) z := by
  rcases @AlternatingMinimization.PrefixState.stage_succ_has_convergent_refinement
      p Ei _ (pi_properSpace (h := fun i ↦ blockProperSpace i))
      (f.toEReal + separableSum g) x hclosed hlevels htraj ψ l.1 l.is_lt with
    ⟨φ, hφ, zNext, hnext⟩
  let ψ' : ℕ → ℕ := ψ ∘ φ
  have hψ' : StrictMono ψ' := by
    intro a b hab
    exact hψ (hφ hab)
  have hiter' :
      Tendsto (fun m ↦ x (ψ' m)) atTop (𝓝 xBar) := by
    simpa [ψ', Function.comp] using! hiter.comp hφ.tendsto_atTop
  have hstage' :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ' m) l.1) atTop (𝓝 z) := by
    simpa [ψ', Function.comp] using! hstage.comp hφ.tendsto_atTop
  have hnext' :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ' m) (l.1 + 1))
        atTop (𝓝 zNext) := by
    simpa [ψ', Function.comp] using hnext
  have hFiter :
      Tendsto (fun m ↦ (f.toEReal + separableSum g) (x (ψ' m))) atTop (𝓝 ((f.toEReal + separableSum g) xBar)) := by
    exact alternating_minimization_tendsto_objective_of_tendsto
      (f.toEReal + separableSum g) hcont hxBar hiter' fun m ↦
        alternating_minimization_iterate_mem_effective_domain (f.toEReal + separableSum g) x htraj (ψ' m)
  have hFshift :
      Tendsto (fun m ↦ (f.toEReal + separableSum g) (x (ψ' m + 1))) atTop (𝓝 ((f.toEReal + separableSum g) xBar)) := by
    exact alternating_minimization_shifted_objective_tendsto (f.toEReal + separableSum g) x htraj hψ' hFiter
  have hFstage :
      Tendsto (fun m ↦ (f.toEReal + separableSum g) (alternating_minimization_prefix_state x (ψ' m) l.1))
        atTop (𝓝 ((f.toEReal + separableSum g) xBar)) := by
    simpa [hvalue] using
      (alternating_minimization_tendsto_objective_of_tendsto
        (f.toEReal + separableSum g) hcont hz hstage' fun m ↦
          (alternating_minimization_prefix_state_mem_effective_domain_and_le
            (f.toEReal + separableSum g) x htraj (ψ' m)
            (alternating_minimization_iterate_mem_effective_domain (f.toEReal + separableSum g) x htraj (ψ' m))
            l.1 (Nat.le_of_lt l.is_lt)).1)
  have hFnext :
      Tendsto (fun m ↦ (f.toEReal + separableSum g) (alternating_minimization_prefix_state x (ψ' m) (l.1 + 1)))
        atTop (𝓝 ((f.toEReal + separableSum g) z)) := by
    have hFnext_xBar :
        Tendsto (fun m ↦ (f.toEReal + separableSum g) (alternating_minimization_prefix_state x (ψ' m) (l.1 + 1)))
          atTop
          (𝓝 ((f.toEReal + separableSum g) xBar)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hFshift hFstage ?_ ?_
      · intro m
        exact alternating_minimization_next_iterate_objective_le_prefix_state
          (f.toEReal + separableSum g) x htraj (ψ' m) (l.1 + 1)
      · intro m
        exact alternating_minimization_prefix_state_succ_objective_le
          (f.toEReal + separableSum g) x htraj (ψ' m) l.1 l.is_lt
    simpa [hvalue] using hFnext_xBar
  have hupdate :
      zNext = Function.update z l (zNext l) := by
    exact alternating_minimization_prefix_state_limit_eq_update x ψ' l hstage' hnext'
  have hyUpdate : Inseparable zNext (Function.update z l (zNext l)) := by
    exact Inseparable.of_eq hupdate
  have hupdatedValue :
      (f.toEReal + separableSum g) (Function.update z l (zNext l)) = (f.toEReal + separableSum g) z :=
    (alternating_minimization_limit_block_updated_value_eq_cluster_value
      (f.toEReal + separableSum g) x hclosed hcont htraj z zNext l hz hyUpdate hnext' hFnext).2
  have hargmin :
      zNext l ∈ alternating_minimization_argmin (f.toEReal + separableSum g) z l := by
    refine (mem_alternating_minimization_argmin_update_iff).2 ?_
    rw [isMinOn_iff]
    intro zi _
    by_cases hzi : zi ∈ effective_domain (g l)
    · have hzUpdate : Function.update z l zi ∈ effective_domain (f.toEReal + separableSum g) :=
        hmodel.update_mem_effective_domain l hz hzi
      have hmovingUpdate :
          ∀ m,
            Function.update
                (alternating_minimization_prefix_state x (ψ' m) l.1)
                l zi ∈ effective_domain (f.toEReal + separableSum g) := by
        intro m
        have hmDom :
            alternating_minimization_prefix_state x (ψ' m) l.1 ∈ effective_domain (f.toEReal + separableSum g) :=
          (alternating_minimization_prefix_state_mem_effective_domain_and_le
            (f.toEReal + separableSum g) x htraj (ψ' m)
            (alternating_minimization_iterate_mem_effective_domain (f.toEReal + separableSum g) x htraj (ψ' m))
            l.1 (Nat.le_of_lt l.is_lt)).1
        exact hmodel.update_mem_effective_domain l hmDom hzi
      exact
        alternating_minimization_limit_block_compare_with_recovered_competitor
          (f.toEReal + separableSum g) x hcont htraj z zNext l hstage' hFnext hupdatedValue hzUpdate
          tendsto_const_nhds hmovingUpdate
    · have hziTop : g l zi = ⊤ := by
        exact top_unique <| not_lt.mp (by simpa [effective_domain] using hzi)
      have hrestNeBot :
          (∑ j ∈ Finset.univ.erase l,
              g j ((Function.update z l zi) j)) ≠ ⊥ := by
        exact
          EReal.finset_sum_ne_bot
            (Finset.univ.erase l)
            (fun j ↦ g j ((Function.update z l zi) j))
            (fun j _ ↦ (hmodel.g_proper j).ne_bot _)
      have hsumTop : separableSum g (Function.update z l zi) = ⊤ := by
        rw [separableSum_apply]
        have hactiveTop : g l ((Function.update z l zi) l) = ⊤ := by
          simpa using hziTop
        calc
          ∑ j : Fin p, g j ((Function.update z l zi) j) =
              g l ((Function.update z l zi) l) +
                ∑ j ∈ Finset.univ.erase l,
                  g j ((Function.update z l zi) j) := by
            symm
            exact
              Finset.add_sum_erase Finset.univ
                (fun j : Fin p ↦ g j ((Function.update z l zi) j))
                (Finset.mem_univ l)
          _ = ⊤ := by
            rw [hactiveTop, EReal.top_add_of_ne_bot hrestNeBot]
      have hcompetitorTop : (f.toEReal + separableSum g) (Function.update z l zi) = ⊤ := by
        rw [Pi.add_apply, hsumTop]
        exact EReal.add_top_of_ne_bot (hmodel.f_ne_bot _)
      rw [hcompetitorTop]
      exact le_top
  have hvalueNext :
      (f.toEReal + separableSum g) zNext = (f.toEReal + separableSum g) z := by
    -- Rewrite the updated-limit value identity through the packaged update equation.
    exact hupdate.symm ▸ hupdatedValue
  exact ⟨ψ', zNext, hψ', hiter', hnext', hupdate, hargmin, hvalueNext⟩

-- Local declaration justification: the block Riesz map requires completeness, inherited from ambient finite dimensionality.
-- Local instance justification (noncanonical choice): ambient finite dimensionality supplies completeness for each block.
attribute [local instance] blockCompleteSpace in
-- Local declaration justification: the stationary-point criterion uses the block's finite-dimensional dual.
-- Local instance justification (noncanonical choice): each block inherits finite dimensionality from the tuple.
attribute [local instance] blockFiniteDimensional in
/-- An exact one-block argmin relation yields the Euclidean block
subdifferential certificate at the same base point. -/
private lemma negativeGradientMemEuclideanSubdifferential_ofExactBlockArgmin
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    {z : (i : Fin p) → Ei i} (i : Fin p)
    (hz : z ∈ effective_domain (f.toEReal + separableSum g))
    (hargmin : z i ∈ alternating_minimization_argmin (f.toEReal + separableSum g) z i) :
    -((∇ f z) i) ∈ euclideanSubdifferential (g i) (z i) := by
  have hzSep :
      z ∈ effective_domain (separableSum g) :=
    (effective_domain_toEReal_composite_iff_separableSum f g).mp hz
  have hzInterior :
      z ∈ interior (effective_domain f.toEReal) :=
    hmodel.g_effective_domain_subset_interior_f_effective_domain hzSep
  have hinactive_ne_bot :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then z j else z j)) ≠ ⊥ := by
    -- Every inactive block penalty avoids `⊥`, so the frozen inactive sum does too.
    simpa using
      EReal.finset_sum_ne_bot
        (Finset.univ.erase i)
        (fun j ↦ g j (if j.1 < i.1 then z j else z j))
        (fun j _ ↦ (hmodel.g_proper j).ne_bot _)
  have hactive_ne_bot :
      alternating_minimization_composite_block_objective f.toEReal g z z i (z i) ≠ ⊥ := by
    -- At the current block value both the smooth slice and the active penalty are finite below.
    simpa [alternating_minimization_composite_block_objective_apply,
      alternating_minimization_block_objective_base_apply] using
      ((EReal.add_ne_bot_iff : f.toEReal z + g i (z i) ≠ ⊥ ↔
          f.toEReal z ≠ ⊥ ∧ g i (z i) ≠ ⊥).2
        ⟨hmodel.f_ne_bot z, (hmodel.g_proper i).ne_bot (z i)⟩)
  have hinactive :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then z j else z j)) =
        (((∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then z j else z j)).toReal : ℝ) :
          EReal) := by
    -- The frozen inactive penalty is a finite constant.
    refine
      inactive_penalty_eq_coe_toReal_of_block_effective_domain
        (f := f.toEReal)
        (g := g)
        (xk := z)
        (xNext := z)
        (i := i)
        hinactive_ne_bot
        hactive_ne_bot
        ?_
    simpa using hz
  have hminFull :
      IsMinOn
        (alternating_minimization_block_objective (f.toEReal + separableSum g) z z i)
        Set.univ
        (z i) := by
    -- Rewrite the fixed-base argmin certificate into the full one-block objective spelling.
    exact (mem_alternating_minimization_argmin_iff).1 hargmin
  have hminBlock :
      IsMinOn
        (alternating_minimization_composite_block_objective f.toEReal g z z i)
        Set.univ
        (z i) := by
    -- Cancel the finite inactive penalty from the objective.
    exact
      (block_objective_minimizer_iff
        (f := f.toEReal)
        (g := g)
        (xk := z)
        (xNext := z)
        (i := i)
        hinactive
        (z i)).1
        hminFull
  have hxBlock :
      z i ∈ effective_domain (g i) :=
    block_mem_effective_domain_of_mem_toEReal_composite f g hmodel.g_proper hz i
  have hfBlockProper :
      IsProperExtendedRealFunction
        (alternating_minimization_block_objective f.toEReal z z i) := by
    refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · intro yi
      simp
    · refine ⟨z i, ?_⟩
      simp [effective_domain, Function.toEReal]
  have hdomBlock :
      effective_domain (g i) ⊆
        interior (finite_domain (alternating_minimization_block_objective f.toEReal z z i)) := by
    -- The real-valued smooth slice has full finite domain after coercion to `EReal`.
    intro yi hyi
    simp [finite_domain, effective_domain,
      Function.toEReal]
  have hdiff : DifferentiableAt ℝ f z :=
    (hmodel.f_toReal_differentiableOn_interior_effective_domain z hzInterior).differentiableAt
      (isOpen_interior.mem_nhds hzInterior)
  have hslice := hdiff.hasFDerivAt_coordinateUpdate i
  have hdiffBlock :
      is_differentiable_at
        (alternating_minimization_block_objective f.toEReal z z i)
        (z i) := by
    refine ⟨hdomBlock hxBlock, ?_⟩
    -- Restrict the ambient derivative of `f` to the active coordinate slice.
    simpa [alternating_minimization_block_objective_base_apply] using
      hslice.differentiableAt
  have hlocal :
      IsLocalMin
        (alternating_minimization_composite_block_objective f.toEReal g z z i)
        (z i) :=
    hminBlock.isLocalMin (by simp)
  have hstationary :
      is_stationary_point
        (alternating_minimization_block_objective f.toEReal z z i)
        (g i)
        (z i) :=
    is_stationary_point_of_isLocalMin
      hfBlockProper
      (hmodel.g_proper i)
      (hmodel.g_convex i)
      hdomBlock
      hxBlock
      hdiffBlock
      hlocal
  rw [is_stationary_point_iff] at hstationary
  have hupdateGradient :
      ∇ (fun yi : Ei i ↦ f (Function.update z i yi)) (z i) =
        ((∇ f z) i) := by
    have hgradHasFDerivAt :
        HasFDerivAt
          (fun yi : Ei i ↦ f (Function.update z i yi))
          (InnerProductSpace.toDualMap ℝ (Ei i)
            (∇ (fun yi : Ei i ↦ f (Function.update z i yi)) (z i)))
          (z i) := by
      -- The one-block slice has a unique ambient gradient at the base point.
      simpa only using!
        hslice.differentiableAt.hasGradientAt.hasFDerivAt
    have hdual :
        InnerProductSpace.toDualMap ℝ (Ei i)
          (∇ (fun yi : Ei i ↦ f (Function.update z i yi)) (z i)) =
        InnerProductSpace.toDualMap ℝ (Ei i)
          ((∇ f z) i) := by
      exact hgradHasFDerivAt.unique
        hslice
    exact (InnerProductSpace.toDualMap ℝ (Ei i)).injective hdual
  have hnegDual :
      (-InnerProductSpace.toDual ℝ (Ei i)
          (∇ (fun yi : Ei i ↦ f (Function.update z i yi)) (z i)) :
          Module.Dual ℝ (Ei i)) =
        InnerProductSpace.toDualMap ℝ (Ei i) (-((∇ f z) i)) := by
    -- Rewrite the stationary dual vector into the Euclidean block-gradient spelling.
    ext d
    simp [InnerProductSpace.toDual_apply_eq_toDualMap_apply, hupdateGradient]
  rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential]
  simpa only [alternating_minimization_block_objective_base_apply, Function.toEReal,
    Function.comp_def, EReal.toReal_coe, hnegDual] using! hstationary.2

omit [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in
/-- On `effective_domain (f.toEReal + separableSum g)`, the composite objective agrees with the
coercion of the real smooth term plus the real block-penalty sum. -/
private lemma alternatingMinimizationCompositeValueEqCoeRealSum
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    {z : (i : Fin p) → Ei i} (hz : z ∈ effective_domain (f.toEReal + separableSum g)) :
    (f.toEReal + separableSum g) z = (((f z + ∑ i : Fin p, (g i (z i)).toReal : ℝ)) : EReal) := by
  -- Normalize both the smooth term and the block penalties to their real-valued representatives.
  rw [Pi.add_apply, separableSum_apply]
  calc
    (((f z : ℝ)) : EReal) + ∑ i : Fin p, g i (z i) =
        (((f z : ℝ)) : EReal) +
          ∑ i : Fin p, ((((g i (z i)).toReal : ℝ)) : EReal) := by
      refine congrArg (fun t : EReal ↦ (((f z : ℝ)) : EReal) + t) ?_
      refine Finset.sum_congr rfl ?_
      intro i _
      exact
        alternatingMinimizationBlockValueEqCoeToReal
          (f := f)
          (g := g)
          hmodel
          hz
          i
    _ = (((f z : ℝ)) : EReal) +
          (((∑ i : Fin p, (g i (z i)).toReal : ℝ)) : EReal) := by
      rw [← EReal.coe_finsetSum Finset.univ (fun i : Fin p ↦ (g i (z i)).toReal)]
    _ = (((f z + ∑ i : Fin p, (g i (z i)).toReal : ℝ)) : EReal) := by
      rw [← EReal.coe_add]

omit [(i : Fin p) → InnerProductSpace ℝ (Ei i)] [FiniteDimensional ℝ ((i : Fin p) → Ei i)]
    [(i : Fin p) → NormedAddCommGroup (Ei i)] in
/-- If the next stage point is obtained by updating the current base at
the same block, then the fixed-base argmin statement is unchanged when the base is switched to the
updated point. -/
private lemma alternatingMinimizationArgminBaseInvariantOfSelfUpdate
    {z zNext : (i : Fin p) → Ei i} {l : Fin p}
    (hupdate : zNext = Function.update z l (zNext l)) :
    zNext l ∈ alternating_minimization_argmin (f.toEReal + separableSum g) z l ↔
      zNext l ∈ alternating_minimization_argmin (f.toEReal + separableSum g) zNext l := by
  rw [mem_alternating_minimization_argmin_update_iff,
    mem_alternating_minimization_argmin_update_iff]
  -- After a self-update on the same block, both fixed-base slices are literally the same.
  rw [hupdate]
  have hslice :
      (fun yi : Ei l ↦ (f.toEReal + separableSum g) (Function.update (Function.update z l (zNext l)) l yi)) =
        fun yi : Ei l ↦ (f.toEReal + separableSum g) (Function.update z l yi) := by
    funext yi
    simp
  simp

omit [(i : Fin p) → InnerProductSpace ℝ (Ei i)] [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in
/-- Replacing block `m` in the earlier stage and subtracting the later
stage point produces exactly the sum of the changed `l`- and `m`-block singleton directions. -/
private lemma alternatingMinimizationBackwardTransportDisplacement
    {zPrev z : (i : Fin p) → Ei i} {l m : Fin p}
    (hlm : l.1 < m.1)
    (hupdate : z = Function.update zPrev l (z l))
    (yi : Ei m) :
    Function.update zPrev m yi - z =
      Pi.single l (zPrev l - z l) + Pi.single m (yi - z m) := by
  -- Compare coordinates: only the `l`- and `m`-blocks change between the two states.
  rw [hupdate]
  ext j
  by_cases hjl : j = l
  · subst j
    have hlm' : l ≠ m := ne_of_lt hlm
    have hml : m ≠ l := ne_of_gt hlm
    simp [Function.update, hlm', hml]
  · by_cases hjm : j = m
    · subst j
      have hlm' : l ≠ m := ne_of_lt hlm
      have hml : m ≠ l := ne_of_gt hlm
      simp [Function.update, hml]
    · simp [Function.update, hjl, hjm]

omit [(i : Fin p) → InnerProductSpace ℝ (Ei i)] [FiniteDimensional ℝ ((i : Fin p) → Ei i)]
    [(i : Fin p) → NormedAddCommGroup (Ei i)] in
/-- After undoing the earlier block-`l` update and changing block `m`,
the real-valued separable penalty sum differs from the later-stage penalty only in the `l`- and
`m`-coordinates. -/
private lemma alternatingMinimizationBackwardTransportPenaltyDifference
    {zPrev z : (i : Fin p) → Ei i} {l m : Fin p}
    (hlm : l.1 < m.1)
    (hupdate : z = Function.update zPrev l (z l))
    (yi : Ei m) :
    (∑ j : Fin p, (g j ((Function.update zPrev m yi) j)).toReal) =
      (∑ j : Fin p, (g j (z j)).toReal) +
        ((g l (zPrev l)).toReal - (g l (z l)).toReal) +
        ((g m yi).toReal - (g m (z m)).toReal) := by
  let y : (i : Fin p) → Ei i := Function.update zPrev m yi
  have hlm_ne : l ≠ m := ne_of_lt hlm
  have hml_ne : m ≠ l := ne_of_gt hlm
  have hm_mem : m ∈ Finset.univ.erase l := by
    simp [hml_ne]
  have hy_split :
      (∑ j : Fin p, (g j (y j)).toReal) =
        (g l (zPrev l)).toReal + (g m yi).toReal +
          Finset.sum ((Finset.univ.erase l).erase m) (fun j ↦ (g j (z j)).toReal) := by
    -- Split the updated penalty sum into the active `l`- and `m`-coordinates and the unchanged
    -- tail coordinates.
    calc
      (∑ j : Fin p, (g j (y j)).toReal) =
          (g l (y l)).toReal +
            Finset.sum (Finset.univ.erase l) (fun j ↦ (g j (y j)).toReal) := by
            symm
            exact Finset.add_sum_erase Finset.univ (fun j ↦ (g j (y j)).toReal) (Finset.mem_univ l)
      _ = (g l (zPrev l)).toReal +
            Finset.sum (Finset.univ.erase l) (fun j ↦ (g j (y j)).toReal) := by
            simp [y, Function.update, hlm_ne]
      _ = (g l (zPrev l)).toReal +
            ((g m (y m)).toReal +
              Finset.sum ((Finset.univ.erase l).erase m) (fun j ↦ (g j (y j)).toReal)) := by
            rw [← Finset.add_sum_erase (Finset.univ.erase l) (fun j ↦ (g j (y j)).toReal) hm_mem]
      _ = (g l (zPrev l)).toReal +
            ((g m yi).toReal +
              Finset.sum ((Finset.univ.erase l).erase m) (fun j ↦ (g j (z j)).toReal)) := by
            have hm_eq : (g m (y m)).toReal = (g m yi).toReal := by
              simp [y]
            have htail_eq :
                Finset.sum ((Finset.univ.erase l).erase m) (fun j ↦ (g j (y j)).toReal) =
                  Finset.sum ((Finset.univ.erase l).erase m) (fun j ↦ (g j (z j)).toReal) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              have hj_ne_m : j ≠ m := (Finset.mem_erase.mp hj).1
              have hj_mem_l : j ∈ Finset.univ.erase l := Finset.mem_of_mem_erase hj
              have hj_ne_l : j ≠ l := (Finset.mem_erase.mp hj_mem_l).1
              have hyj : y j = zPrev j := by
                simp [y, hj_ne_m]
              have hzj : z j = zPrev j := by
                simpa [Function.update, hj_ne_l] using
                  congrArg (fun w : (i : Fin p) → Ei i ↦ w j) hupdate
              rw [hyj, hzj]
            rw [hm_eq, htail_eq]
      _ = (g l (zPrev l)).toReal + (g m yi).toReal +
            Finset.sum ((Finset.univ.erase l).erase m) (fun j ↦ (g j (z j)).toReal) := by
            ring
  have hz_split :
      (∑ j : Fin p, (g j (z j)).toReal) =
        (g l (z l)).toReal + (g m (z m)).toReal +
          Finset.sum ((Finset.univ.erase l).erase m) (fun j ↦ (g j (z j)).toReal) := by
    -- Split the later-stage penalty sum in the same two-coordinate normal form.
    calc
      (∑ j : Fin p, (g j (z j)).toReal) =
          (g l (z l)).toReal +
            Finset.sum (Finset.univ.erase l) (fun j ↦ (g j (z j)).toReal) := by
            symm
            exact Finset.add_sum_erase Finset.univ (fun j ↦ (g j (z j)).toReal) (Finset.mem_univ l)
      _ = (g l (z l)).toReal +
            ((g m (z m)).toReal +
              Finset.sum ((Finset.univ.erase l).erase m) (fun j ↦ (g j (z j)).toReal)) := by
            rw [← Finset.add_sum_erase (Finset.univ.erase l) (fun j ↦ (g j (z j)).toReal) hm_mem]
      _ = (g l (z l)).toReal + (g m (z m)).toReal +
            Finset.sum ((Finset.univ.erase l).erase m) (fun j ↦ (g j (z j)).toReal) := by
            ring
  -- Compare the two split penalty sums and isolate the changed `l`- and `m`-blocks.
  linarith [hy_split, hz_split]

-- Local declaration justification: the block Riesz map requires completeness, inherited from ambient finite dimensionality.
-- Local instance justification (noncanonical choice): ambient finite dimensionality supplies completeness for each block.
attribute [local instance] blockCompleteSpace in
/-- Later exact block-minimizer data at stage `z` transports the target
block argmin statement backward across an earlier exact update on block `l < m`. -/
private lemma alternatingMinimizationTransportExactBlockArgminBackward
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    (hf_convex : ConvexOn ℝ Set.univ f)
    {zPrev z : (i : Fin p) → Ei i} {l m : Fin p}
    (hlm : l.1 < m.1)
    (hzPrev : zPrev ∈ effective_domain (f.toEReal + separableSum g))
    (hz : z ∈ effective_domain (f.toEReal + separableSum g))
    (hupdate : z = Function.update zPrev l (z l))
    (hvalue : (f.toEReal + separableSum g) z = (f.toEReal + separableSum g) zPrev)
    (harg_l : z l ∈ alternating_minimization_argmin (f.toEReal + separableSum g) z l)
    (harg_m : z m ∈ alternating_minimization_argmin (f.toEReal + separableSum g) z m) :
    zPrev m ∈ alternating_minimization_argmin (f.toEReal + separableSum g) zPrev m := by
  rw [mem_alternating_minimization_argmin_update_iff, isMinOn_iff]
  intro yi _
  by_cases hyi : yi ∈ effective_domain (g m)
  · let y : (i : Fin p) → Ei i := Function.update zPrev m yi
    have hy : y ∈ effective_domain (f.toEReal + separableSum g) :=
      hmodel.update_mem_effective_domain m hzPrev hyi
    have hzSep :
        z ∈ effective_domain (separableSum g) :=
      (effective_domain_toEReal_composite_iff_separableSum f g).mp hz
    have hzInterior :
        z ∈ interior (effective_domain f.toEReal) :=
      hmodel.g_effective_domain_subset_interior_f_effective_domain hzSep
    have hdiff :
        DifferentiableAt ℝ f z := by
      -- The standing smoothness owner gives differentiability of `f` on the later-stage base.
      exact
        (hmodel.f_toReal_differentiableOn_interior_effective_domain z hzInterior).differentiableAt
          (isOpen_interior.mem_nhds hzInterior)
    have hlCert := negativeGradientMemEuclideanSubdifferential_ofExactBlockArgmin
      (f := f) (g := g) hmodel l hz harg_l
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hlCert
    have hlSub :
        inner ℝ (-((∇ f z) l)) (zPrev l - z l) ≤
          (g l (zPrev l)).toReal - (g l (z l)).toReal := by
      simpa only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDualMap_apply_apply] using
        subgradient_eval_le_toReal_sub (g l) (z l) (zPrev l)
          (fun w _ ↦ (hmodel.g_proper l).ne_bot w)
          (block_mem_effective_domain_of_mem_toEReal_composite f g hmodel.g_proper hz l)
          (block_mem_effective_domain_of_mem_toEReal_composite f g hmodel.g_proper hzPrev l)
          hlCert
    have hmCert := negativeGradientMemEuclideanSubdifferential_ofExactBlockArgmin
      (f := f) (g := g) hmodel m hz harg_m
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hmCert
    have hmSub :
        inner ℝ (-((∇ f z) m)) (yi - z m) ≤
          (g m yi).toReal - (g m (z m)).toReal := by
      simpa only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDualMap_apply_apply] using
        subgradient_eval_le_toReal_sub (g m) (z m) yi
          (fun w _ ↦ (hmodel.g_proper m).ne_bot w)
          (block_mem_effective_domain_of_mem_toEReal_composite f g hmodel.g_proper hz m)
          hyi hmCert
    have hdisp :
        y - z =
          Pi.single l (zPrev l - z l) + Pi.single m (yi - z m) := by
      -- Keep the transport geometry in the two-coordinate normal form.
      simpa [y] using
        alternatingMinimizationBackwardTransportDisplacement
          (zPrev := zPrev)
          (z := z)
          (l := l)
          (m := m)
          hlm
          hupdate
          yi
    have hinner_l :
        inner ℝ (∇ f z) (Pi.single l (zPrev l - z l) : (i : Fin p) → Ei i) =
          inner ℝ ((∇ f z) l) (zPrev l - z l) := by
      -- Evaluating the ambient pairing on the singleton `l`-direction recovers the block pairing.
      simpa [InnerProductSpace.toDualMap_apply_apply] using
        alternatingMinimizationAmbientToDualApplySingleEqBlock
          (Ei := Ei)
          (i := l)
          (v := ∇ f z)
          (d := zPrev l - z l)
    have hinner_m :
        inner ℝ (∇ f z) (Pi.single m (yi - z m) : (i : Fin p) → Ei i) =
          inner ℝ ((∇ f z) m) (yi - z m) := by
      -- Do the same normalization for the moving target block `m`.
      simpa [InnerProductSpace.toDualMap_apply_apply] using
        alternatingMinimizationAmbientToDualApplySingleEqBlock
          (Ei := Ei)
          (i := m)
          (v := ∇ f z)
          (d := yi - z m)
    have hinner_disp :
        inner ℝ (∇ f z) (y - z) =
          inner ℝ ((∇ f z) l) (zPrev l - z l) +
            inner ℝ ((∇ f z) m) (yi - z m) := by
      -- The displacement only uses the `l`- and `m`-coordinates, so the ambient pairing splits.
      rw [hdisp, inner_add_right, hinner_l, hinner_m]
    have hinner_lower :
        ((g l (z l)).toReal - (g l (zPrev l)).toReal) +
            ((g m (z m)).toReal - (g m yi).toReal) ≤
          inner ℝ (∇ f z) (y - z) := by
      have hlGrad :
          (g l (z l)).toReal - (g l (zPrev l)).toReal ≤
            inner ℝ ((∇ f z) l) (zPrev l - z l) := by
        have hlSub' :
            -inner ℝ ((∇ f z) l) (zPrev l - z l) ≤
              (g l (zPrev l)).toReal - (g l (z l)).toReal := by
          simpa using hlSub
        linarith
      have hmGrad :
          (g m (z m)).toReal - (g m yi).toReal ≤
            inner ℝ ((∇ f z) m) (yi - z m) := by
        have hmSub' :
            -inner ℝ ((∇ f z) m) (yi - z m) ≤
              (g m yi).toReal - (g m (z m)).toReal := by
          simpa using hmSub
        linarith
      rw [hinner_disp]
      linarith [hlGrad, hmGrad]
    have hsupport :
        f y ≥ f z + inner ℝ (∇ f z) (y - z) := by
      simpa only [InnerProductSpace.toDual_apply_apply] using
        hf_convex.firstOrder_of_hasFDerivAt hdiff.hasGradientAt.hasFDerivAt
          (Set.mem_univ z) (Set.mem_univ y)
    let sz : ℝ := ∑ j : Fin p, (g j (z j)).toReal
    let sy : ℝ := ∑ j : Fin p, (g j (y j)).toReal
    have hpenalty :
        sy = sz + ((g l (zPrev l)).toReal - (g l (z l)).toReal) +
          ((g m yi).toReal - (g m (z m)).toReal) := by
      -- Normalize the penalty gap once so the final arithmetic stays on `ℝ`.
      simpa [sy, sz, y] using
        alternatingMinimizationBackwardTransportPenaltyDifference
          (g := g)
          (zPrev := zPrev)
          (z := z)
          (l := l)
          (m := m)
          hlm
          hupdate
          yi
    have hreal_le : f z + sz ≤ f y + sy := by
      -- Convex support plus the two block subgradient inequalities force the competitor value up.
      linarith
    have hzValue :
        (f.toEReal + separableSum g) z = (((f z + sz : ℝ)) : EReal) := by
      simpa [sz] using
        alternatingMinimizationCompositeValueEqCoeRealSum
          (f := f)
          (g := g)
          hmodel
          hz
    have hyValue :
        (f.toEReal + separableSum g) y = (((f y + sy : ℝ)) : EReal) := by
      simpa [sy, y] using
        alternatingMinimizationCompositeValueEqCoeRealSum
          (f := f)
          (g := g)
          hmodel
          hy
    have htransport : (f.toEReal + separableSum g) z ≤ (f.toEReal + separableSum g) y := by
      -- Once both objective values are normalized to `ℝ`, the transport inequality is scalar.
      rw [hzValue, hyValue]
      exact_mod_cast hreal_le
    calc
      (f.toEReal + separableSum g) (Function.update zPrev m (zPrev m)) = (f.toEReal + separableSum g) zPrev := by simp
      _ = (f.toEReal + separableSum g) z := by simpa using hvalue.symm
      _ ≤ (f.toEReal + separableSum g) y := htransport
      _ = (f.toEReal + separableSum g) (Function.update zPrev m yi) := by simp [y]
  · have hyi_top : g m yi = ⊤ := by
      by_contra hyi_top
      exact hyi (mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hyi_top))
    have hrest_ne_bot :
        (∑ j ∈ Finset.univ.erase m, g j ((Function.update zPrev m yi) j)) ≠ ⊥ := by
      exact
        EReal.finset_sum_ne_bot
          (Finset.univ.erase m)
          (fun j ↦ g j ((Function.update zPrev m yi) j))
          (fun j _ ↦ (hmodel.g_proper j).ne_bot _)
    have hsum_top : separableSum g (Function.update zPrev m yi) = ⊤ := by
      -- An infeasible block competitor forces the separable penalty sum to be `⊤`.
      rw [separableSum_apply]
      calc
        ∑ j : Fin p, g j ((Function.update zPrev m yi) j) =
            g m ((Function.update zPrev m yi) m) +
              ∑ j ∈ Finset.univ.erase m, g j ((Function.update zPrev m yi) j) := by
              symm
              exact
                Finset.add_sum_erase
                  Finset.univ
                  (fun j ↦ g j ((Function.update zPrev m yi) j))
                  (Finset.mem_univ m)
        _ = ⊤ := by
              rw [show g m ((Function.update zPrev m yi) m) = ⊤ by simpa [Function.update] using hyi_top,
                EReal.top_add_of_ne_bot hrest_ne_bot]
    have hy_top : (f.toEReal + separableSum g) (Function.update zPrev m yi) = ⊤ := by
      rw [Pi.add_apply, hsum_top]
      exact EReal.add_top_of_ne_bot (hmodel.f_ne_bot _)
    -- In the infeasible branch the competitor value is `⊤`, so minimality is immediate.
    calc
      (f.toEReal + separableSum g) (Function.update zPrev m (zPrev m)) = (f.toEReal + separableSum g) zPrev := by simp
      _ ≤ (f.toEReal + separableSum g) (Function.update zPrev m yi) := by simp [hy_top]

/-- For any finite stage depth `N`, one can refine the cluster-point
subsequence so that stage `N` converges to a point `z N`, while every earlier stage transition in
that refined chain is recorded as an exact one-block update preserving the objective value. -/
private lemma alternatingMinimizationStageChain
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    (hclosed : LowerSemicontinuous (f.toEReal + separableSum g))
    (hcont : ContinuousOn (f.toEReal + separableSum g) (effective_domain (f.toEReal + separableSum g)))
    (hlevels : ∀ α : ℝ, Bornology.IsBounded {y | (f.toEReal + separableSum g) y ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory (f.toEReal + separableSum g) x)
    {xBar : (i : Fin p) → Ei i}
    (hxBar_dom : xBar ∈ effective_domain (f.toEReal + separableSum g))
    (hxBar : MapClusterPt xBar atTop x) :
    ∀ N, ∀ hN : N ≤ p,
      ∃ ψ : ℕ → ℕ, ∃ z : ℕ → ((i : Fin p) → Ei i),
        StrictMono ψ ∧
          Tendsto (fun m ↦ x (ψ m)) atTop (𝓝 xBar) ∧
          Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) N)
            atTop
            (𝓝 (z N)) ∧
          z 0 = xBar ∧
          (f.toEReal + separableSum g) (z N) = (f.toEReal + separableSum g) xBar ∧
          ∀ l, ∀ hl : l < N,
            let i : Fin p := ⟨l, lt_of_lt_of_le hl hN⟩
            z (l + 1) = Function.update (z l) i (z (l + 1) i) ∧
              z (l + 1) i ∈ alternating_minimization_argmin (f.toEReal + separableSum g) (z l) i ∧
              (f.toEReal + separableSum g) (z (l + 1)) = (f.toEReal + separableSum g) (z l) := by
  intro N hN
  induction N with
  | zero =>
      rcases MapClusterPt.tendsto_subseq hxBar with ⟨ψ, hψ, hiter⟩
      -- At stage `0`, the prefix state is the iterate itself, so the chain is constant at `xBar`.
      refine ⟨ψ, fun _ ↦ xBar, hψ, hiter, ?_, rfl, rfl, ?_⟩
      · simpa using! hiter
      · intro l hl
        exact (Nat.not_lt_zero _ hl).elim
  | succ N ih =>
      have hNle : N ≤ p := Nat.le_of_succ_le hN
      have hNlt : N < p := Nat.lt_of_succ_le hN
      rcases ih hNle with
        ⟨ψ, z, hψ, hiter, hstage, hz0, hvalue, hblocks⟩
      have hzN : z N ∈ effective_domain (f.toEReal + separableSum g) := by
        -- Every recorded stage value stays on the initial cluster-point objective level.
        refine mem_effective_domain.mpr ?_
        simpa [hvalue] using mem_effective_domain.mp hxBar_dom
      let i : Fin p := ⟨N, hNlt⟩
      rcases alternatingMinimizationStageStepLimitPackage
          (f := f)
          (g := g)
          (x := x)
          hmodel
          hclosed
          hcont
          hlevels
          htraj
          (xBar := xBar)
          (z := z N)
          (ψ := ψ)
          hψ
          hxBar_dom
          hiter
          hzN
          hvalue
          i
          hstage with
        ⟨ψ', zNext, hψ', hiter', hnext, hupdate, hargmin, hvalueNext⟩
      let z' : ℕ → ((i : Fin p) → Ei i) := Function.update z (N + 1) zNext
      refine ⟨ψ', z', hψ', hiter', ?_, ?_, ?_, ?_⟩
      · -- The refined subsequence now records the new stage `N + 1` limit.
        simpa [z'] using hnext
      · -- Earlier stages are untouched by updating only the new index `N + 1`.
        simpa [z', Function.update] using hz0
      · -- The new endpoint still lies on the same objective level as `xBar`.
        calc
          (f.toEReal + separableSum g) (z' (N + 1)) = (f.toEReal + separableSum g) zNext := by simp [z']
          _ = (f.toEReal + separableSum g) (z N) := hvalueNext
          _ = (f.toEReal + separableSum g) xBar := hvalue
      · intro l hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlN | rfl
        · -- Route correction: preserve the previously recorded stage history verbatim.
          have hl_neN : l ≠ N := Nat.ne_of_lt hlN
          have hl_ne : l ≠ N + 1 := Nat.ne_of_lt (Nat.lt_trans hlN (Nat.lt_succ_self N))
          simpa [z', Function.update, hl_neN, hl_ne] using hblocks l hlN
        · -- Append the new stage certificate returned by the one-step package.
          refine ⟨?_, ?_, ?_⟩
          · simpa [z', i, Function.update] using hupdate
          · simpa [z', i, Function.update] using hargmin
          · simpa [z', Function.update] using hvalueNext

/-- Every target block of a cluster point belongs to the fixed-base
alternating-minimization argmin set at that cluster point. -/
private lemma alternatingMinimizationClusterPointBlockArgmin
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hclosed : LowerSemicontinuous (f.toEReal + separableSum g))
    (hcont : ContinuousOn (f.toEReal + separableSum g) (effective_domain (f.toEReal + separableSum g)))
    (hlevels : ∀ α : ℝ, Bornology.IsBounded {y | (f.toEReal + separableSum g) y ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory (f.toEReal + separableSum g) x)
    {xBar : (i : Fin p) → Ei i}
    (hxBar_dom : xBar ∈ effective_domain (f.toEReal + separableSum g))
    (hxBar : MapClusterPt xBar atTop x)
    (m : Fin p) :
    xBar m ∈ alternating_minimization_argmin (f.toEReal + separableSum g) xBar m := by
  rcases alternatingMinimizationStageChain
      (f := f)
      (g := g)
      (x := x)
      hmodel
      hclosed
      hcont
      hlevels
      htraj
      hxBar_dom
      hxBar
      (m.1 + 1)
      (Nat.succ_le_of_lt m.is_lt) with
    ⟨ψ, z, hψ, hiter, hstage, hz0, hvalue, hblocks⟩
  have hmStage :
      z (m.1 + 1) = Function.update (z m.1) m (z (m.1 + 1) m) ∧
        z (m.1 + 1) m ∈ alternating_minimization_argmin (f.toEReal + separableSum g) (z m.1) m ∧
        (f.toEReal + separableSum g) (z (m.1 + 1)) = (f.toEReal + separableSum g) (z m.1) := by
    -- The stage-chain certificate at `l = m` is the starting point for the backward transport.
    simpa using hblocks m.1 (Nat.lt_succ_self m.1)
  rcases hmStage with ⟨hmUpdate, hmArg, hmValue⟩
  have hmSuccDom : z (m.1 + 1) ∈ effective_domain (f.toEReal + separableSum g) := by
    -- The final stage of the chain stays on the cluster-point objective level.
    refine mem_effective_domain.mpr ?_
    simpa [hvalue] using mem_effective_domain.mp hxBar_dom
  have hmDom : z m.1 ∈ effective_domain (f.toEReal + separableSum g) := by
    -- The stage-`m` point has the same objective value as the stage-`m+1` update.
    refine mem_effective_domain.mpr ?_
    simpa [hmValue] using mem_effective_domain.mp hmSuccDom
  have hmBase :
      z m.1 m ∈ alternating_minimization_argmin (f.toEReal + separableSum g) (z m.1) m :=
    let hmValueUpdate :
        (f.toEReal + separableSum g) (Function.update (z m.1) m (z (m.1 + 1) m)) = (f.toEReal + separableSum g) (z m.1) := by
      exact hmUpdate ▸ hmValue
    alternating_minimization_base_coordinate_mem_argmin_of_limit
      (f.toEReal + separableSum g)
      (z m.1)
      (z (m.1 + 1))
      m
      hmArg
      hmValueUpdate
  have hzero :
      z 0 ∈ effective_domain (f.toEReal + separableSum g) ∧ z 0 m ∈ alternating_minimization_argmin (f.toEReal + separableSum g) (z 0) m := by
    refine Nat.decreasingInduction' (m := 0) (n := m.1) ?_ (Nat.zero_le m.1) ?_
    · intro k hk _ hkNext
      let l : Fin p := ⟨k, Nat.lt_trans hk m.is_lt⟩
      have hkStage :
          z (k + 1) = Function.update (z k) l (z (k + 1) l) ∧
            z (k + 1) l ∈ alternating_minimization_argmin (f.toEReal + separableSum g) (z k) l ∧
            (f.toEReal + separableSum g) (z (k + 1)) = (f.toEReal + separableSum g) (z k) := by
        -- Read the recorded step at stage `k` using the common refined subsequence.
        simpa [l] using hblocks k (Nat.lt_succ_of_lt hk)
      rcases hkStage with ⟨hkUpdate, hkArg, hkValue⟩
      have hkArgSelf :
          z (k + 1) l ∈ alternating_minimization_argmin (f.toEReal + separableSum g) (z (k + 1)) l := by
        -- The stored block-`l` argmin can be switched to the self-updated base.
        exact
          (alternatingMinimizationArgminBaseInvariantOfSelfUpdate
            (f := f)
            (g := g)
            hkUpdate).1 hkArg
      have hkDom : z k ∈ effective_domain (f.toEReal + separableSum g) := by
        -- Equal objective values transport effective-domain membership backward one stage.
        refine mem_effective_domain.mpr ?_
        simpa [hkValue] using mem_effective_domain.mp hkNext.1
      exact
        ⟨hkDom,
          alternatingMinimizationTransportExactBlockArgminBackward
            (f := f)
            (g := g)
            hmodel
            hf_convex
            hk
            hkDom
            hkNext.1
            hkUpdate
            hkValue
            hkArgSelf
            hkNext.2⟩
    · exact ⟨hmDom, hmBase⟩
  -- The stage chain starts at `z 0 = xBar`, so the transported block argmin lives at `xBar`.
  simpa [hz0] using hzero.2

/-- Every sequential cluster point of an exact cyclic alternating-minimization trajectory
globally minimizes the composite objective when the real smooth term is convex, the composite
model assumptions hold, and all real sublevels are bounded. -/
theorem alternating_minimization_cluster_point_is_global_minimizer
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hlevels : ∀ α : ℝ, Bornology.IsBounded {y | (f.toEReal + separableSum g) y ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory (f.toEReal + separableSum g) x)
    {xBar : (i : Fin p) → Ei i} (hxBar : MapClusterPt xBar atTop x) :
    IsMinOn (f.toEReal + separableSum g) Set.univ xBar := by
  rcases hmodel.objective_regular with
    ⟨hclosed, hcont⟩
  have hxBar_dom :
      xBar ∈ effective_domain (f.toEReal + separableSum g) :=
    AlternatingMinimization.ClusterPoint.mem_effective_domain_of_initial_sublevel
      (f.toEReal + separableSum g) x hclosed htraj hxBar
  have hcoord : is_coordinatewise_minimum (f.toEReal + separableSum g) xBar := by
    refine ⟨hxBar_dom, ?_⟩
    intro m
    -- Each block of the cluster point solves its fixed-base one-block problem by the refined
    -- stage-chain construction and backward transport of exact later-stage optimality.
    exact (mem_alternating_minimization_argmin_iff).1 <|
        alternatingMinimizationClusterPointBlockArgmin
          (f := f)
          (g := g)
          (x := x)
          hmodel
          hf_convex
          hclosed
          hcont
          hlevels
          htraj
          hxBar_dom
          hxBar
          m
  exact
    alternating_minimization_coordinatewise_minimum_is_global_minimizer
      f
      g
      hmodel
      hf_convex
      hcoord

/-- Under the composite model assumptions and bounded real sublevels, each sequential cluster
point of an exact cyclic trajectory belongs to the unconstrained solution set if the real smooth
term is convex. -/
theorem alternating_minimization_cluster_point_mem_solution_set
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hlevels : ∀ α : ℝ, Bornology.IsBounded {y | (f.toEReal + separableSum g) y ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory (f.toEReal + separableSum g) x)
    {xBar : (i : Fin p) → Ei i} (hxBar : MapClusterPt xBar atTop x) :
    xBar ∈ unconstrained_problem_solutions (f.toEReal + separableSum g) := by
  rw [mem_unconstrained_problem_solutions_iff]
  exact alternating_minimization_cluster_point_is_global_minimizer
    f g x hmodel hf_convex hlevels htraj hxBar

/-- For a composite model with a real convex smooth term and bounded real sublevels, an exact
cyclic alternating-minimization trajectory has bounded range and every sequential cluster point
globally minimizes the composite objective. -/
theorem alternating_minimization_bounded_and_cluster_points_optimal
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hlevels : ∀ α : ℝ, Bornology.IsBounded {y | (f.toEReal + separableSum g) y ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory (f.toEReal + separableSum g) x) :
    Bornology.IsBounded (Set.range x) ∧
      ∀ ⦃xBar : (i : Fin p) → Ei i⦄,
        MapClusterPt xBar atTop x →
          IsMinOn (f.toEReal + separableSum g) Set.univ xBar := by
  constructor
  · exact alternating_minimization_trajectory_range_bounded (f.toEReal + separableSum g) x hlevels htraj
  · intro xBar hxBar
    exact alternating_minimization_cluster_point_is_global_minimizer
      f g x hmodel hf_convex hlevels htraj hxBar

end
