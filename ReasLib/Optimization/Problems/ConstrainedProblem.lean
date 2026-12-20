/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Order.Minimizer
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Topology.Instances.EReal.Function
import Mathlib.Tactic.Linarith

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constrained convex minimization

The module packages real-valued convex Lipschitz objectives on closed convex
feasible sets and proper lower semicontinuous convex extended-real objectives
with specified optimal sets and values. It relates the real restriction of
an objective to optimality and proves a quadratic growth bound from strong
convexity on the feasible set.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 8 and 10.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A constrained convex Lipschitz minimization problem has a nonempty closed convex
feasible set and a globally convex real-valued objective with the specified Lipschitz bound. -/
class IsConvexLipschitzConstrainedMinimizationProblem
    (h : E → ℝ) (C : Set E) (ℓh : NNReal) : Prop where
  constraint_nonempty : C.Nonempty
  constraint_closed : IsClosed C
  constraint_convex : Convex ℝ C
  objective_convex : ConvexOn ℝ Set.univ h
  objective_lipschitz : LipschitzWith ℓh h

/-- Nonemptiness, closedness and convexity of the feasible set, together with global
convexity and the specified Lipschitz bound for the objective, form a constrained convex
Lipschitz minimization problem. -/
instance IsConvexLipschitzConstrainedMinimizationProblem.of_facts
    (h : E → ℝ) (C : Set E) (ℓh : NNReal)
    [facts : Fact (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      ConvexOn ℝ Set.univ h ∧ LipschitzWith ℓh h)] :
    IsConvexLipschitzConstrainedMinimizationProblem h C ℓh where
  constraint_nonempty := facts.out.1
  constraint_closed := facts.out.2.1
  constraint_convex := facts.out.2.2.1
  objective_convex := facts.out.2.2.2.1
  objective_lipschitz := facts.out.2.2.2.2

/-- A constrained convex Lipschitz minimization problem canonically makes the real-valued
objective proper after coercion to `EReal`. -/
theorem IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_proper
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    IsProperExtendedRealFunction h.toEReal :=
  Function.toEReal_isProper h

/-- A constrained convex Lipschitz minimization problem makes the real-valued objective
lower semicontinuous after coercion to `EReal`. -/
theorem IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_lowerSemicontinuous
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    LowerSemicontinuous h.toEReal :=
  Function.toEReal_lowerSemicontinuous_of_lipschitz hproblem.objective_lipschitz

/-- A constrained convex Lipschitz minimization problem makes the real-valued objective convex
after coercion to `EReal`. -/
theorem IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_convex
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    is_convex_function h.toEReal :=
  Function.toEReal_isConvexFunction hproblem.objective_convex

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A proper, lower-semicontinuous convex extended-real objective on a real inner-product
space, with a nonempty closed convex feasible set contained in the interior of its effective
domain, a specified nonempty set of feasible minimizers, and a real optimal value equal to the
greatest lower bound of the feasible objective values. -/
class IsConstrainedConvexProblem
    (f : E → EReal) (C XStar : Set E) (fOpt : ℝ) : Prop
    extends IsProperExtendedRealFunction f where
  closed : LowerSemicontinuous f
  convex : is_convex_function f
  feasible_nonempty : C.Nonempty
  feasible_closed : IsClosed C
  feasible_convex : Convex ℝ C
  feasible_subset_interior_effective_domain : C ⊆ interior (effective_domain f)
  optimal_set_eq : XStar = constrained_problem_solutions f C
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB : IsGLB (f '' C) (fOpt : EReal)

/-- A constrained convex problem packages both existence of minimizers and the
greatest-lower-bound characterization of the optimal value. -/
instance instFactConstrainedConvexOptimalSetNonemptyAndOptimalValueIsGLB
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    [h : IsConstrainedConvexProblem f C XStar fOpt] :
    Fact (XStar.Nonempty ∧ IsGLB (f '' C) (fOpt : EReal)) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB⟩

/-- At every feasible point of a constrained convex problem, the real objective value
`(f y).toReal` is at least the optimal value `fOpt`. -/
lemma feasible_objective_value_sub_fOpt_nonneg
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt) {y : E}
    (hy : y ∈ C) :
    0 ≤ (f y).toReal - fOpt := by
  have hyImage : f y ∈ f '' C := by
    exact ⟨y, hy, rfl⟩
  have hlower : (fOpt : EReal) ≤ f y :=
    h_problem.optimal_value_isGLB.left hyImage
  have hyDom : y ∈ effective_domain f := by
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hy)
  have hyTop : f y ≠ ⊤ := ne_of_lt hyDom
  have hyBot : f y ≠ ⊥ := h_problem.ne_bot y
  have hreal : (fOpt : EReal) ≤ (((f y).toReal : ℝ) : EReal) := by
    simpa [EReal.coe_toReal hyTop hyBot] using hlower
  have hreal' : fOpt ≤ (f y).toReal := EReal.coe_le_coe_iff.mp hreal
  linarith

namespace IsConstrainedConvexProblem

/-- For a constrained convex problem on a finite-dimensional real inner-product space,
the real part of the objective is continuous at every interior point of its effective domain. -/
theorem continuousAt_toReal
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt) {y : E}
    (hy : y ∈ interior (effective_domain f)) :
    ContinuousAt (fun z : E ↦ (f z).toReal) y := by
  have hconv :
      ConvexOn ℝ (effective_domain f) (fun z : E ↦ (f z).toReal) :=
    convexOn_toReal_of_is_convex_function h_problem.convex
      (fun z hz ↦ h_problem.ne_bot z)
  have hcontOn :
      ContinuousOn (fun z : E ↦ (f z).toReal) (interior (effective_domain f)) :=
    hconv.continuousOn_interior
  -- The interior of a convex domain is open, so continuity within the interior is ordinary
  -- continuity at the chosen point.
  exact (hcontOn y hy).continuousAt (isOpen_interior.mem_nhds hy)

/-- A feasible point of a constrained convex problem whose real objective value equals the
recorded optimum `fOpt` belongs to the specified optimal set `XStar`. -/
theorem mem_optimal_of_toReal_eq
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt) {y : E}
    (hyC : y ∈ C) (hyOpt : (f y).toReal = fOpt) :
    y ∈ XStar := by
  have hyDom : y ∈ effective_domain f := by
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hyC)
  have hyTop : f y ≠ ⊤ := ne_of_lt hyDom
  have hyBot : f y ≠ ⊥ := h_problem.ne_bot y
  have hyEq : f y = (fOpt : EReal) := by
    calc
      f y = (((f y).toReal : ℝ) : EReal) := by
        symm
        exact EReal.coe_toReal hyTop hyBot
      _ = (fOpt : EReal) := by
        simp [hyOpt]
  rw [h_problem.optimal_set_eq, mem_constrained_problem_solutions_iff_mem_and_forall_le]
  refine ⟨hyC, ?_⟩
  intro z hzC
  have hzImage : f z ∈ f '' C := ⟨z, hzC, rfl⟩
  have hglb : (fOpt : EReal) ≤ f z := h_problem.optimal_value_isGLB.left hzImage
  simpa [hyEq] using hglb

/-- At every feasible point of a constrained convex problem, the real objective value
is at least the optimal value. -/
theorem objective_gap_nonneg
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt) {y : E} (hy : y ∈ C) :
    0 ≤ (f y).toReal - fOpt := by
  have hyImage : f y ∈ f '' C := by
    exact ⟨y, hy, rfl⟩
  have hlower : (fOpt : EReal) ≤ f y :=
    h_problem.optimal_value_isGLB.1 hyImage
  have hyDom : y ∈ effective_domain f := by
    -- Feasibility puts `y` inside the finite-valued domain of the objective.
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hy)
  have hyTop : f y ≠ ⊤ := ne_of_lt hyDom
  have hyBot : f y ≠ ⊥ := h_problem.ne_bot y
  have hvalue_eq :
      (((f y).toReal : ℝ) : EReal) = f y := by
    -- Feasible objective values are finite, so coercing back from `toReal` recovers them.
    exact EReal.coe_toReal hyTop hyBot
  have hreal : fOpt ≤ (f y).toReal := by
    exact EReal.coe_le_coe_iff.mp (hlower.trans_eq hvalue_eq.symm)
  exact sub_nonneg.mpr hreal

-- Proof sketch: the strong-convexity segment inequality on the feasible chord from `xStar` to `y`
-- shows that every feasible comparison point must lie above the quadratic model centered at the
-- constrained minimizer `xStar`.
/-- For a constrained convex problem whose real objective is strongly convex with modulus
`σ > 0`, the objective gap at any feasible `y` is at least `(σ / 2) ‖y - xStar‖²` for every
constrained minimizer `xStar`. -/
theorem quadratic_growth
    {f : E → EReal} {C XStar : Set E} {fOpt σ : ℝ}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ)
    {xStar y : E} (hxStar : xStar ∈ XStar) (hy : y ∈ C) :
    (σ / 2) * ‖y - xStar‖ ^ (2 : ℕ) ≤ (f y).toReal - fOpt := by
  let φ : E → ℝ := fun z ↦ (f z).toReal
  let c : ℝ := (σ / 2) * ‖y - xStar‖ ^ (2 : ℕ)
  have hxStar_data : xStar ∈ C ∧ IsMinOn f C xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hxStar_dom : xStar ∈ effective_domain f := by
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hxStar_data.1)
  have hy_dom : y ∈ effective_domain f := by
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hy)
  have hmin_real : ∀ {z : E}, z ∈ C → φ xStar ≤ φ z := by
    intro z hz
    have hxStar_top : f xStar ≠ ⊤ := ne_of_lt hxStar_dom
    have hxStar_bot : f xStar ≠ ⊥ := h_problem.ne_bot xStar
    have hz_dom : z ∈ effective_domain f := by
      exact interior_subset (h_problem.feasible_subset_interior_effective_domain hz)
    have hz_top : f z ≠ ⊤ := ne_of_lt hz_dom
    have hz_bot : f z ≠ ⊥ := h_problem.ne_bot z
    have hmin : f xStar ≤ f z := (isMinOn_iff.mp hxStar_data.2) z hz
    have hmin_coe :
        (((f xStar).toReal : ℝ) : EReal) ≤ (((f z).toReal : ℝ) : EReal) := by
      simpa [EReal.coe_toReal hxStar_top hxStar_bot, EReal.coe_toReal hz_top hz_bot] using hmin
    exact EReal.coe_le_coe_iff.mp hmin_coe
  have happrox :
      ∀ n : ℕ, (n : ℝ) / (n + 1 : ℝ) * c ≤ φ y - φ xStar := by
    intro n
    let a : ℝ := (n : ℝ) / (n + 1 : ℝ)
    let b : ℝ := 1 / (n + 1 : ℝ)
    let z : E := a • xStar + b • y
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp
    have hzC : z ∈ C := by
      dsimp [z]
      exact h_problem.feasible_convex hxStar_data.1 hy ha hb hab
    have hz_dom : z ∈ effective_domain f := by
      exact interior_subset (h_problem.feasible_subset_interior_effective_domain hzC)
    have hmin_mid : φ xStar ≤ φ z := hmin_real hzC
    have hstrong_mid :
        φ z ≤ a * φ xStar + b * φ y - a * b * c := by
      dsimp [φ, z, c]
      simpa [mul_assoc, mul_left_comm, mul_comm, norm_sub_rev] using
        h_strong.2 hxStar_dom hy_dom ha hb hab
    have hb_pos : 0 < b := by positivity
    have hscaled :
        0 ≤ b * (φ y - φ xStar - a * c) := by
      have hcombine :
          φ xStar ≤ a * φ xStar + b * φ y - a * b * c := by
        exact le_trans hmin_mid hstrong_mid
      have hrewrite :
          a * φ xStar + b * φ y - a * b * c - φ xStar =
            b * (φ y - φ xStar - a * c) := by
        have ha' : a = 1 - b := by
          linarith
        rw [ha']
        ring
      have hcombine' : 0 ≤ a * φ xStar + b * φ y - a * b * c - φ xStar := by
        linarith
      simpa [hrewrite] using hcombine'
    have hgoal_nonneg : 0 ≤ φ y - φ xStar - a * c := by
      by_contra hneg
      have hneg' : φ y - φ xStar - a * c < 0 := lt_of_not_ge hneg
      have : b * (φ y - φ xStar - a * c) < 0 := by
        exact mul_neg_of_pos_of_neg hb_pos hneg'
      linarith
    simpa [a] using hgoal_nonneg
  have hfull : c ≤ φ y - φ xStar := by
    by_cases hxy : y = xStar
    · subst hxy
      simp [c, φ]
    · have hc_pos : 0 < c := by
        dsimp [c]
        have hnorm_pos : 0 < ‖y - xStar‖ ^ (2 : ℕ) := by
          positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hxy)]
        positivity
      by_contra hlt
      have hgap_pos : 0 < (c - (φ y - φ xStar)) / c := by
        have : 0 < c - (φ y - φ xStar) := by
          linarith
        exact div_pos this hc_pos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap_pos
      have hfrac :
          (φ y - φ xStar) / c < (n : ℝ) / (n + 1 : ℝ) := by
        have hleft :
            1 - (1 / (n + 1 : ℝ)) > 1 - ((c - (φ y - φ xStar)) / c) := by
          linarith
        have hleft' : (n : ℝ) / (n + 1 : ℝ) = 1 - 1 / (n + 1 : ℝ) := by
          field_simp
          ring
        have hright' : 1 - ((c - (φ y - φ xStar)) / c) = (φ y - φ xStar) / c := by
          have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
          field_simp [hc_ne]
          ring
        linarith
      have hlt' : φ y - φ xStar < (n : ℝ) / (n + 1 : ℝ) * c := by
        have hmul := mul_lt_mul_of_pos_right hfrac hc_pos
        have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
        field_simp [hc_ne] at hmul
        have hn1pos : 0 < (n + 1 : ℝ) := by positivity
        have hmul' : (φ y - φ xStar) * (n + 1 : ℝ) < (n : ℝ) * c := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
        have hdiv : φ y - φ xStar < ((n : ℝ) * c) / (n + 1 : ℝ) := by
          have hmul'' :
              (φ y - φ xStar) * (n + 1 : ℝ) <
                (((n : ℝ) * c) / (n + 1 : ℝ)) * (n + 1 : ℝ) := by
            simpa [hn1pos.ne', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul'
          have hdiv' :
              ((φ y - φ xStar) * (n + 1 : ℝ)) / (n + 1 : ℝ) <
                ((n : ℝ) * c) / (n + 1 : ℝ) := by
            exact (div_lt_iff₀ hn1pos).2 hmul''
          simpa [hn1pos.ne', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv'
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
      have hge := happrox n
      linarith
  -- Rewrite the optimal-point value to the recorded optimum and isolate the desired gap.
  have hvalue :
      (σ / 2) * ‖y - xStar‖ ^ (2 : ℕ) ≤ (f y).toReal - (f xStar).toReal := by
    simpa [φ, c] using hfull
  have hopt : f xStar = (fOpt : EReal) :=
    IsGLB.unique
      (by simpa [Set.mem_image] using! (hxStar_data.2.isGLB hxStar_data.1))
      h_problem.optimal_value_isGLB
  rw [hopt, EReal.toReal_coe] at hvalue
  exact hvalue

end IsConstrainedConvexProblem

end
