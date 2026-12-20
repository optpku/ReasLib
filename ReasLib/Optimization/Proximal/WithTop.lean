/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Set.Indicator
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Tactic.Ring

/-!
# Proximal sets and Moreau envelopes for WithTop objectives

For a `WithTop ℝ` objective, `Moreau.prox` takes the global minimizers
after adding the squared distance to the center with coefficient `t / 2`.
`Moreau.envelope` takes the infimum in `EReal` using coefficient
`1 / (2 * t)`. At positive `t`, a proximal minimizer at reciprocal
parameter attains the envelope value.

For the sum of two set indicators, the module identifies the proximal
problem with quadratic minimization on their nonempty intersection and
proves invariance of the proximal set under positive rescaling.
-/

public section

universe u

namespace Moreau

variable {E : Type u} [NormedAddCommGroup E]

/-- The objective obtained by adding a squared-norm penalty of coefficient `a` centered at `x`. -/
@[expose] noncomputable def objective (σ : E → WithTop ℝ) (a : ℝ) (x u : E) : WithTop ℝ :=
  σ u + WithTop.some (a * ‖u - x‖ ^ 2)

/-- The proximal set contains all global minimizers of the objective with coefficient `t / 2`. -/
@[expose] def prox (σ : E → WithTop ℝ) (t : ℝ) (x : E) : Set E :=
  {u | IsMinOn (objective σ (t / 2) x) Set.univ u}

/-- The Moreau envelope is the infimum in `EReal` of the objective with
coefficient `1 / (2 * t)`. -/
@[expose] noncomputable def envelope (σ : E → WithTop ℝ) (t : ℝ) (x : E) : EReal :=
  ⨅ u : E, (WithBot.some (objective σ (1 / (2 * t)) x u) : EReal)

/-- The penalized value is the original value plus the finite quadratic penalty. -/
lemma objective_apply (σ : E → WithTop ℝ) (a : ℝ) (x u : E) :
    objective σ a x u = σ u + WithTop.some (a * ‖u - x‖ ^ 2) := by
  -- Evaluating the objective unfolds the quadratic penalty at `u`.
  rfl

/-- Membership in the proximal set is global minimality for the penalized objective. -/
lemma mem_prox_iff {σ : E → WithTop ℝ} {t : ℝ} {x u : E} :
    u ∈ prox σ t x ↔ IsMinOn (objective σ (t / 2) x) Set.univ u := by
  -- Membership in the defining set is precisely its minimizing predicate.
  rfl

/-- The envelope evaluates to the indexed infimum of the embedded objective values. -/
lemma envelope_eq_iInf (σ : E → WithTop ℝ) (t : ℝ) (x : E) :
    envelope σ t x = ⨅ u : E, (WithBot.some (objective σ (1 / (2 * t)) x u) : EReal) := by
  -- Unfold the envelope to expose its infimum in `EReal`.
  rfl

/-- For `0 < t`, a proximal minimizer at the reciprocal parameter `t⁻¹` attains the envelope
value at `t`. -/
lemma envelope_eq_of_mem_prox {σ : E → WithTop ℝ} {t : ℝ} {x u : E}
    (ht : 0 < t) (hu : u ∈ prox σ t⁻¹ x) :
    envelope σ t x = WithBot.some (objective σ (1 / (2 * t)) x u) := by
  -- Match the reciprocal proximal coefficient with the envelope coefficient.
  have hCoeff : t⁻¹ / 2 = 1 / (2 * t) := by rw [inv_div_left, one_div]
  have hMin := mem_prox_iff.mp hu
  rw [hCoeff, isMinOn_univ_iff] at hMin
  -- The infimum is at most the value at `u`, which is itself a lower bound.
  rw [envelope_eq_iInf]
  refine le_antisymm (iInf_le _ u) (le_iInf fun v ↦ ?_)
  exact WithBot.coe_le_coe.mpr (hMin v)

/-- Adding a quadratic penalty to the sum of two extended-real indicators gives the
indicator of their intersection plus the finite squared-norm penalty. -/
lemma objective_indicatorTop_add (A B : Set E) (a : ℝ) (U : E) :
    objective (fun V ↦ A.indicatorTop V + B.indicatorTop V) a U =
      fun V ↦ (A ∩ B).indicatorTop V + WithTop.some (a * ‖V - U‖ ^ 2) := by
  funext V
  simp only [objective_apply, Set.indicatorTop_inter_eq_add]

/-- For a nonempty intersection, the proximal set of the sum of two indicators consists
of the points in the intersection that minimize the quadratic penalty with coefficient
`t / 2` over that intersection. -/
lemma prox_indicatorTop_add_eq_argmin (A B : Set E) (t : ℝ) (U : E)
    (h : (A ∩ B).Nonempty) :
    prox (fun V ↦ A.indicatorTop V + B.indicatorTop V) t U =
      {V | V ∈ A ∩ B ∧ IsMinOn (fun W ↦ (t / 2) * ‖W - U‖ ^ 2) (A ∩ B) V} := by
  obtain ⟨W, hW⟩ := h
  ext V
  rw [mem_prox_iff, objective_indicatorTop_add, isMinOn_univ_iff,
    Set.mem_ofPred_eq, isMinOn_iff]
  constructor
  · intro hMin
    by_cases hV : V ∈ A ∩ B
    · refine ⟨hV, fun Y hY ↦ WithTop.coe_le_coe.mp ?_⟩
      simpa only [Set.indicatorTop_of_mem _ _ hV, Set.indicatorTop_of_mem _ _ hY,
        zero_add] using hMin Y
    · have hWitness := hMin W
      rw [Set.indicatorTop_of_notMem _ _ hV, Set.indicatorTop_of_mem _ _ hW,
        WithTop.top_add, zero_add] at hWitness
      exact (not_le_of_gt (WithTop.coe_lt_top _) hWitness).elim
  · rintro ⟨hV, hMin⟩ Y
    by_cases hY : Y ∈ A ∩ B
    · simpa only [Set.indicatorTop_of_mem _ _ hV, Set.indicatorTop_of_mem _ _ hY,
        zero_add] using WithTop.coe_le_coe.mpr (hMin Y hY)
    · rw [Set.indicatorTop_of_notMem _ _ hY, WithTop.top_add]
      exact le_top

/-- Scaling the quadratic coefficient of an
indicator objective by `t > 0` scales its finite values and fixes `⊤`. -/
private lemma objectiveIndicatorTopAddRescale
    (A B : Set E) (U V : E) {t : ℝ} (ht : 0 < t) :
    Moreau.objective (fun X ↦ A.indicatorTop X + B.indicatorTop X) (t / 2) U V =
      (OrderIso.mulLeft₀ t ht).withTopCongr
        (Moreau.objective (fun X ↦ A.indicatorTop X + B.indicatorTop X) (1 / 2) U V) := by
  -- Only on the intersection are both indicator terms zero.
  by_cases hA : V ∈ A
  · by_cases hB : V ∈ B
    · have hscale : (t / 2) * ‖V - U‖ ^ 2 = t * ((1 / 2) * ‖V - U‖ ^ 2) := by
        ring
      simpa only [Moreau.objective_apply, Set.indicatorTop_of_mem _ _ hA,
        Set.indicatorTop_of_mem _ _ hB, zero_add, OrderIso.withTopCongr_apply,
        WithTop.map_coe, OrderIso.mulLeft₀_apply] using congrArg WithTop.some hscale
    · simp only [Moreau.objective_apply, Set.indicatorTop_of_notMem _ _ hB,
        WithTop.add_top, WithTop.top_add, OrderIso.withTopCongr_apply, WithTop.map_top]
  · simp only [Moreau.objective_apply, Set.indicatorTop_of_notMem _ _ hA,
      WithTop.top_add, OrderIso.withTopCongr_apply, WithTop.map_top]

/-- The proximal set for two indicator constraints
is independent of the positive quadratic coefficient, even if the constraints
have empty intersection. -/
theorem prox_indicatorTop_add_eq_at_one
    (A B : Set E) (U : E) {t : ℝ} (ht : 0 < t) :
    Moreau.prox (fun X ↦ A.indicatorTop X + B.indicatorTop X) t U =
      Moreau.prox (fun X ↦ A.indicatorTop X + B.indicatorTop X) 1 U := by
  -- The rescaling order isomorphism preserves all comparisons, including ties.
  ext V
  simp only [mem_prox_iff, isMinOn_univ_iff,
    objectiveIndicatorTopAddRescale A B U _ ht, OrderIso.le_iff_le]

end Moreau
