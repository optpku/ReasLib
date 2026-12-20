/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SeparableSum
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReasLib.Data.Real.Positive
public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Semicontinuity.Basic
import ReasLib.Data.EReal.FiniteSum

/-!
# Block-separable composite minimization

The objective is a smooth term plus a finite sum of convex block penalties.
Domain compatibility makes the total objective lower semicontinuous and
continuous on its effective domain, and permits a block replacement anywhere
in the effective domain of that block's penalty. The convex model used in
rate estimates also supplies a uniform distance bound from each positive
sublevel to every minimizer.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

@[expose] public section

universe u

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, NormedSpace ℝ (Ei i)]

/-- A block-separable composite model has proper, lower semicontinuous, convex block terms
continuous on their effective domains. Its smooth term avoids bottom, is lower semicontinuous
with convex effective domain, and has a real-valued restriction differentiable on the interior
of that domain. The effective domain of the separable sum lies in that interior. -/
class IsAlternatingMinimizationCompositeModel
    (f : ((i : Fin p) → Ei i) → EReal)
    (g : (i : Fin p) → Ei i → EReal) : Prop where
  g_proper (i : Fin p) : IsProperExtendedRealFunction (g i)
  g_closed (i : Fin p) : LowerSemicontinuous (g i)
  g_convex (i : Fin p) : is_convex_function (g i)
  g_continuousOn_effective_domain (i : Fin p) :
    ContinuousOn (g i) (effective_domain (g i))
  f_ne_bot (x : (i : Fin p) → Ei i) : f x ≠ ⊥
  f_closed : LowerSemicontinuous f
  f_effective_domain_convex : Convex ℝ (effective_domain f)
  f_toReal_differentiableOn_interior_effective_domain :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (interior (effective_domain f))
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain (separableSum g) ⊆ interior (effective_domain f)

namespace IsAlternatingMinimizationCompositeModel

variable {f : ((i : Fin p) → Ei i) → EReal}
variable {g : (i : Fin p) → Ei i → EReal}

/-- The blockwise properness assumptions and the domain-compatibility clause force
`effective_domain f` to be nonempty. -/
theorem f_effective_domain_nonempty
    (h : IsAlternatingMinimizationCompositeModel f g) :
    (effective_domain f).Nonempty := by
  rcases (separableSum_proper g h.g_proper).effective_domain_nonempty with ⟨x, hx⟩
  exact ⟨x, interior_subset (h.g_effective_domain_subset_interior_f_effective_domain hx)⟩

/-- The smooth term of a block-separable composite model is proper. -/
theorem f_proper
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f where
  ne_bot := h.f_ne_bot
  effective_domain_nonempty := h.f_effective_domain_nonempty

/-- A block-separable composite model induces properness of its smooth term. -/
theorem instIsProperExtendedRealFunction
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f :=
  h.f_proper

open Filter
open scoped BigOperators Topology

/-- The block-separable sum of the proper penalties of a composite model never attains `⊥`. -/
private lemma alternating_minimization_separableSum_ne_bot
    (hmodel : IsAlternatingMinimizationCompositeModel f g) :
    ∀ z : (i : Fin p) → Ei i, separableSum g z ≠ ⊥ :=
  (separableSum_proper g hmodel.g_proper).ne_bot

/-- The objective `f + separableSum g` of a composite model never attains `⊥`. -/
private lemma alternating_minimization_composite_objective_ne_bot
    (hmodel : IsAlternatingMinimizationCompositeModel f g) :
    ∀ z : (i : Fin p) → Ei i, (f + separableSum g) z ≠ ⊥ := by
  intro z
  -- The smooth term and the block-separable penalty both avoid `⊥`.
  rw [Pi.add_apply, EReal.add_ne_bot_iff]
  exact ⟨hmodel.f_ne_bot z, alternating_minimization_separableSum_ne_bot (f := f) (g := g) hmodel z⟩

/-- The effective domain of a composite model objective is contained in that of its separable penalty. -/
theorem mem_separableSum_effective_domain
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    {z : (i : Fin p) → Ei i} (hz : z ∈ effective_domain (f + separableSum g)) :
    z ∈ effective_domain (separableSum g) := by
  -- If the separable penalty were `⊤`, then the full composite objective would also be `⊤`.
  refine mem_effective_domain.mpr <| lt_top_iff_ne_top.mpr ?_
  intro hsep_top
  have hF_top : (f + separableSum g) z = ⊤ := by
    rw [Pi.add_apply, hsep_top]
    exact EReal.add_top_of_ne_bot (hmodel.f_ne_bot z)
  exact (lt_top_iff_ne_top.mp (mem_effective_domain.mp hz)) hF_top

/-- At a feasible point of a composite model, every coordinate is in the effective domain of its
block penalty. -/
private lemma alternating_minimization_block_mem_effective_domain
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    {z : (i : Fin p) → Ei i} (hz : z ∈ effective_domain (f + separableSum g)) (i : Fin p) :
    z i ∈ effective_domain (g i) := by
  -- First move from the composite effective domain to the separable penalty effective domain.
  exact
    block_mem_effective_domain_of_mem_separableSum_effective_domain
      g
      hmodel.g_proper
      (mem_separableSum_effective_domain
        (f := f)
        (g := g)
        hmodel
        hz)
      i

/-- Replacing a block of a feasible point by a point in that block penalty's effective domain
preserves feasibility for the composite objective. -/
theorem update_mem_effective_domain
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    {z : (i : Fin p) → Ei i} (i : Fin p) {yi : Ei i}
    (hz : z ∈ effective_domain (f + separableSum g)) (hyi : yi ∈ effective_domain (g i)) :
    Function.update z i yi ∈ effective_domain (f + separableSum g) := by
  let y : (i : Fin p) → Ei i := Function.update z i yi
  have hzSeparable : z ∈ effective_domain (separableSum g) :=
    mem_separableSum_effective_domain
      (f := f) (g := g) hmodel hz
  have hyBlock : ∀ j : Fin p, y j ∈ effective_domain (g j) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [y]
    · simpa [y, Function.update, hji] using
        block_mem_effective_domain_of_mem_separableSum_effective_domain
          g hmodel.g_proper hzSeparable j
  have hySeparable : y ∈ effective_domain (separableSum g) := by
    rw [mem_effective_domain, separableSum_apply]
    exact
      ereal_sum_lt_top Finset.univ (fun j ↦ g j (y j))
        (fun j _ ↦ mem_effective_domain.mp (hyBlock j))
  have hyF : y ∈ effective_domain f :=
    interior_subset (hmodel.g_effective_domain_subset_interior_f_effective_domain hySeparable)
  change y ∈ effective_domain (f + separableSum g)
  rw [mem_effective_domain, Pi.add_apply]
  exact
    EReal.add_lt_top (mem_effective_domain.mp hyF).ne
      (mem_effective_domain.mp hySeparable).ne

/-- At a feasible point of a composite model, each block penalty value equals the coercion of its
real value to `EReal`. -/
private lemma alternating_minimization_block_value_eq_coe_toReal
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    {z : (i : Fin p) → Ei i} (hz : z ∈ effective_domain (f + separableSum g)) (i : Fin p) :
    g i (z i) = ((((g i (z i)).toReal : ℝ)) : EReal) := by
  -- On the composite effective domain, the active block penalty is finite and hence a real
  -- coercion in `EReal`.
  exact
    (EReal.coe_toReal
      (mem_effective_domain.mp
        (alternating_minimization_block_mem_effective_domain
          (f := f)
          (g := g)
          hmodel
          hz
          i)).ne
      ((hmodel.g_proper i).ne_bot (z i))).symm

/-- A composite model objective is lower semicontinuous everywhere and continuous on its effective
domain. -/
theorem objective_regular
    (hmodel : IsAlternatingMinimizationCompositeModel f g) :
    LowerSemicontinuous (f + separableSum g) ∧ ContinuousOn (f + separableSum g) (effective_domain (f + separableSum g)) := by
  have hsep_ne_bot :
      ∀ z : (i : Fin p) → Ei i, separableSum g z ≠ ⊥ :=
    alternating_minimization_separableSum_ne_bot (f := f) (g := g) hmodel
  have hdom_subset :
      effective_domain (f + separableSum g) ⊆ interior (effective_domain f) := by
    intro z hz
    exact
      hmodel.g_effective_domain_subset_interior_f_effective_domain
        (mem_separableSum_effective_domain
          (f := f)
          (g := g)
          hmodel
          hz)
  have hclosed : LowerSemicontinuous (f + separableSum g) := by
    -- Global lower semicontinuity follows from the model assumptions on `f` and `separableSum g`.
    refine hmodel.f_closed.add' (separableSum_closed g hmodel.g_closed) ?_
    intro z
    exact EReal.continuousAt_add (.inr (hsep_ne_bot z)) (.inl (hmodel.f_ne_bot z))
  have hf_cont :
      ContinuousOn (fun z ↦ ((f z).toReal : EReal)) (effective_domain (f + separableSum g)) := by
    -- Differentiability on `interior (effective_domain f)` gives continuity of the finite-valued
    -- smooth term on the composite effective domain.
    refine
      (continuous_coe_real_ereal.continuousOn : ContinuousOn ((↑) : ℝ → EReal) Set.univ).comp
        ?_
        ?_
    · intro z hz
      exact
        ContinuousWithinAt.mono
          ((
            hmodel.f_toReal_differentiableOn_interior_effective_domain z (hdom_subset hz)
              ).continuousWithinAt)
          hdom_subset
    · intro z hz
      simp
  have hsep_cont :
      ContinuousOn (separableSum g) (effective_domain (f + separableSum g)) := by
    classical
    -- Rewrite the separable penalty as a finite real-valued sum on the composite effective domain.
    rw [continuousOn_iff_continuous_domRestrict]
    have htermReal :
        ∀ i : Fin p, Continuous (fun z : effective_domain (f + separableSum g) ↦ (g i (z.1 i)).toReal) := by
      intro i
      have htermOn :
          ContinuousOn (fun z : effective_domain (f + separableSum g) ↦ g i (z.1 i)) Set.univ := by
        refine
          (hmodel.g_continuousOn_effective_domain i).comp
            (((continuous_apply i).comp continuous_subtype_val).continuousOn)
            ?_
        intro z hz
        simpa using
          alternating_minimization_block_mem_effective_domain
            (f := f)
            (g := g)
            hmodel
            z.property
            i
      have htoRealOn :
          ContinuousOn (fun z : effective_domain (f + separableSum g) ↦ (g i (z.1 i)).toReal) Set.univ := by
        refine EReal.continuousOn_toReal.comp htermOn ?_
        intro z hz
        have hblock :
            z.1 i ∈ effective_domain (g i) :=
          alternating_minimization_block_mem_effective_domain
            (f := f)
            (g := g)
            hmodel
            z.property
            i
        have htop : g i (z.1 i) ≠ ⊤ := (mem_effective_domain.mp hblock).ne
        have hbot : g i (z.1 i) ≠ ⊥ := (hmodel.g_proper i).ne_bot (z.1 i)
        simp [htop, hbot]
      exact continuousOn_univ.mp htoRealOn
    have hsumReal :
        Continuous (fun z : effective_domain (f + separableSum g) ↦ ∑ i : Fin p, (g i (z.1 i)).toReal) := by
      exact continuous_finsetSum Finset.univ (fun i _ ↦ htermReal i)
    have hsumCoe :
        Continuous
          (fun z : effective_domain (f + separableSum g) ↦
            (((∑ i : Fin p, (g i (z.1 i)).toReal : ℝ)) : EReal)) :=
      continuous_coe_real_ereal.comp hsumReal
    have hsumEq :
        (fun z : effective_domain (f + separableSum g) ↦ separableSum g z.1) =
          fun z : effective_domain (f + separableSum g) ↦
            (((∑ i : Fin p, (g i (z.1 i)).toReal : ℝ)) : EReal) := by
      funext z
      rw [separableSum_apply]
      calc
        ∑ i : Fin p, g i (z.1 i) = ∑ i : Fin p, ((((g i (z.1 i)).toReal : ℝ)) : EReal) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact
            alternating_minimization_block_value_eq_coe_toReal
              (f := f)
              (g := g)
              hmodel
              z.property
              i
        _ = (((∑ i : Fin p, (g i (z.1 i)).toReal : ℝ)) : EReal) := by
          simpa using (ereal_coe_sum Finset.univ (fun i : Fin p ↦ (g i (z.1 i)).toReal)).symm
    change Continuous (fun z : effective_domain (f + separableSum g) ↦ separableSum g z.1)
    rw [hsumEq]
    exact hsumCoe
  have hcont : ContinuousOn (f + separableSum g) (effective_domain (f + separableSum g)) := by
    intro z hz
    have hsum :
        ContinuousWithinAt
          (fun y ↦ ((f y).toReal : EReal) + separableSum g y)
          (effective_domain (f + separableSum g))
          z := by
      -- At points of `effective_domain (f + separableSum g)`, both summands are finite and the `EReal` addition map
      -- is continuous at their value pair.
      exact
        ContinuousAt.comp₂_continuousWithinAt
          (f := fun p : EReal × EReal ↦ p.1 + p.2)
          (g := fun y ↦ ((f y).toReal : EReal))
          (h := separableSum g)
          (s := effective_domain (f + separableSum g))
          (x := z)
          (EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _)))
          (hf_cont z hz)
          (hsep_cont z hz)
    -- On `effective_domain (f + separableSum g)`, the smooth term equals its `toReal` coercion.
    refine hsum.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp [Pi.add_apply, EReal.coe_toReal
          (mem_effective_domain.mp (interior_subset (hdom_subset hy))).ne
          (hmodel.f_ne_bot y)]
    · simp [Pi.add_apply, EReal.coe_toReal
          (mem_effective_domain.mp (interior_subset (hdom_subset hz))).ne
          (hmodel.f_ne_bot z)]
  exact ⟨hclosed, hcont⟩

end IsAlternatingMinimizationCompositeModel

end

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]

/-- A finite-block convex-rate problem has a proper, lower semicontinuous, convex separable
penalty and a convex, globally `Lf`-smooth real-valued term `f`. The objective
`f.toEReal + separableSum g` has nonempty minimizer set `XStar` and real optimal value
`FOpt`. For each positive level, a single positive radius bounds the distance from every
point in that sublevel to every minimizer. -/
class IsAlternatingMinimizationConvexRateProblem
    (f : ((i : Fin p) → Ei i) → ℝ) (g : ∀ i : Fin p, Ei i → EReal)
    (XStar : outParam (Set ((i : Fin p) → Ei i))) (FOpt : outParam ℝ)
    (Lf : outParam NNReal) : Prop
    extends IsFastProximalGradientProblem f (separableSum g) XStar FOpt Lf where
  bounded_sublevel_distance_to_each_optimal_point (α : PosReal) :
    ∃ Rα : PosReal, ∀ {x xStar : (i : Fin p) → Ei i},
      (f.toEReal + separableSum g) x ≤ ((α : ℝ) : EReal) →
      xStar ∈ XStar →
      ‖x - xStar‖ ≤ (Rα : ℝ)

namespace IsAlternatingMinimizationConvexRateProblem

open Metric

variable {f : ((i : Fin p) → Ei i) → ℝ} {g : ∀ i : Fin p, Ei i → EReal}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ} {Lf : NNReal}

/-- A finite-block convex-rate problem gives a composite smooth minimization problem
with smooth term `f.toEReal` and aggregate regularizer `separableSum g`. -/
theorem toIsCompositeSmoothMinimizationProblem
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf) :
    IsCompositeSmoothMinimizationProblem f.toEReal (separableSum g) XStar FOpt Lf :=
  h.toIsFastProximalGradientProblem.toIsCompositeSmoothMinimizationProblem

/-- A finite-block convex-rate problem supplies the composite smooth minimization
instance for `f.toEReal` and `separableSum g`. -/
instance instCompositeSmooth
    [h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf] :
    IsCompositeSmoothMinimizationProblem f.toEReal (separableSum g) XStar FOpt Lf :=
  h.toIsCompositeSmoothMinimizationProblem

/-- A finite-block convex-rate problem gives a convex composite smooth minimization
problem with smooth term `f.toEReal` and aggregate regularizer `separableSum g`. -/
theorem toIsConvexCompositeSmoothMinimizationProblem
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf) :
    IsConvexCompositeSmoothMinimizationProblem f.toEReal (separableSum g) XStar FOpt Lf :=
  h.toIsFastProximalGradientProblem.toIsConvexCompositeSmoothMinimizationProblem

/-- A finite-block convex-rate problem supplies the convex composite smooth
minimization instance for `f.toEReal` and `separableSum g`. -/
instance instConvexCompositeSmooth
    [h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf] :
    IsConvexCompositeSmoothMinimizationProblem f.toEReal (separableSum g) XStar FOpt Lf :=
  h.toIsConvexCompositeSmoothMinimizationProblem

/-- At each positive objective level, the pairwise radius also bounds the distance
from every point in the sublevel to the nonempty minimizer set. -/
theorem bounded_sublevel_distance_to_optimal_set
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf)
    (α : PosReal) :
    ∃ Rα : PosReal,
      ∀ ⦃x : (i : Fin p) → Ei i⦄,
        (f.toEReal + separableSum g) x ≤ ((α : ℝ) : EReal) → infDist x XStar ≤ Rα := by
  -- Compare with one minimizer to apply the pairwise radius.
  rcases h.bounded_sublevel_distance_to_each_optimal_point α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro x hx
  rcases h.optimal_set_nonempty with ⟨xStar, hxStar⟩
  refine (infDist_le_dist_of_mem hxStar).trans ?_
  simpa [dist_eq_norm] using hRα hx hxStar

/-- If the objective at `x0` is at most a positive level, one positive radius bounds the
distance from every point in the sublevel of `x0` to every minimizer. -/
theorem bounded_initial_sublevel_distance_to_each_optimal_point
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf)
    {x0 : (i : Fin p) → Ei i} {α : PosReal}
    (hx0 : (f.toEReal + separableSum g) x0 ≤ ((α : ℝ) : EReal)) :
    ∃ Rα : PosReal,
      ∀ {x xStar : (i : Fin p) → Ei i},
        (f.toEReal + separableSum g) x ≤ (f.toEReal + separableSum g) x0 →
        xStar ∈ XStar →
        ‖x - xStar‖ ≤ (Rα : ℝ) := by
  -- Every point in the sublevel of `x0` is also in the sublevel at level `α`.
  rcases h.bounded_sublevel_distance_to_each_optimal_point α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro x xStar hx hxStar
  exact hRα (hx.trans hx0) hxStar

/-- If the objective at `x0` is at most a positive level, one positive radius bounds the
distance from every point in the sublevel of `x0` to the nonempty minimizer set. -/
theorem bounded_initial_sublevel_distance_to_optimal_set
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf)
    {x0 : (i : Fin p) → Ei i} {α : PosReal}
    (hx0 : (f.toEReal + separableSum g) x0 ≤ ((α : ℝ) : EReal)) :
    ∃ Rα : PosReal,
      ∀ ⦃x : (i : Fin p) → Ei i⦄,
        (f.toEReal + separableSum g) x ≤ (f.toEReal + separableSum g) x0 →
        infDist x XStar ≤ Rα := by
  rcases h.bounded_initial_sublevel_distance_to_each_optimal_point hx0 with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro x hx
  rcases h.optimal_set_nonempty with ⟨xStar, hxStar⟩
  refine (infDist_le_dist_of_mem hxStar).trans ?_
  simpa [dist_eq_norm] using hRα hx hxStar


end IsAlternatingMinimizationConvexRateProblem

end
