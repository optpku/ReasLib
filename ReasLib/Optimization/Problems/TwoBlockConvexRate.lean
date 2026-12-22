/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.TwoBlock
public import ReasLib.Optimization.Problems.AlternatingMinimization

/-!
# Two-block convex objectives for alternating minimization

The model combines a jointly convex coupling with uniform smoothness
bounds in each block and two proper lower semicontinuous convex penalties.
It records an attained real optimal value and a uniform radius bounding
the distance from each positive sublevel to every minimizer.

The radius also bounds the distance to the optimal set and applies to
an initial sublevel contained in a positive sublevel. With a separate
global smoothness bound on the coupling, the two-block model induces the
finite-block model on vectors indexed by Fin 2.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

@[expose] public section

universe u

section

variable {E1 : Type u} {E2 : Type u}
variable [NormedAddCommGroup E1] [NormedSpace ℝ E1]
variable [NormedAddCommGroup E2] [NormedSpace ℝ E2]

/-- A two-block convex rate problem has a jointly convex real coupling with uniform
frozen-slice smoothness bounds and proper lower semicontinuous convex penalties. Its nonempty
minimizer set and real optimal value are specified, and each positive sublevel lies within a
uniform radius of every minimizer. -/
class IsTwoBlockAlternatingMinimizationConvexRateProblem
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (XStar : outParam (Set (E1 × E2))) (FOpt : outParam ℝ)
    (L1 : outParam PosReal) (L2 : outParam PosReal) : Prop where
  g1_proper : IsProperExtendedRealFunction g1
  g1_closed : LowerSemicontinuous g1
  g1_convex : is_convex_function g1
  g2_proper : IsProperExtendedRealFunction g2
  g2_closed : LowerSemicontinuous g2
  g2_convex : is_convex_function g2
  f_convex : ConvexOn ℝ Set.univ f
  f_x1_smooth :
    ∀ z2 : E2, is_l_smooth_on (fun y1 ↦ f (y1, z2)) Set.univ (PosReal.toNNReal L1)
  f_x2_smooth :
    ∀ z1 : E1, is_l_smooth_on (fun y2 ↦ f (z1, y2)) Set.univ (PosReal.toNNReal L2)
  optimal_set_eq :
    XStar = unconstrained_problem_solutions
      (two_block_alternating_minimization_objective f.toEReal g1 g2)
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB :
    IsGLB (Set.range (two_block_alternating_minimization_objective f.toEReal g1 g2))
      (FOpt : EReal)
  bounded_sublevel_distance_to_each_optimal_point (α : PosReal) :
    ∃ Rα : PosReal, ∀ {y xStar : E1 × E2},
      two_block_alternating_minimization_objective f.toEReal g1 g2 y ≤ ((α : ℝ) : EReal) →
      xStar ∈ XStar →
      ‖y - xStar‖ ≤ (Rα : ℝ)

namespace TwoBlockConvexRate

open Metric

variable {f : E1 × E2 → ℝ} {g1 : E1 → EReal} {g2 : E2 → EReal}
variable {XStar : Set (E1 × E2)} {FOpt : ℝ} {L1 L2 : PosReal}

/-- A two-block convex rate problem induces a finite-block convex rate problem on its
dependent `Fin 2` vector representation if the transported coupling is globally smooth at the
maximum of the two slice moduli. -/
theorem toIsAlternatingMinimizationConvexRateProblem
    (h : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2)
    (hfull_smooth :
      is_l_smooth_on
        (twoBlockAlternatingMinimizationSmoothTerm f)
        Set.univ
        (twoBlockAlternatingMinimizationGlobalSmoothness L1 L2)) :
    IsAlternatingMinimizationConvexRateProblem
      (twoBlockAlternatingMinimizationSmoothTerm f)
      (twoBlockAlternatingMinimizationPenalties g1 g2)
      (twoBlockAlternatingMinimizationOptimalSet XStar)
      FOpt
      (twoBlockAlternatingMinimizationGlobalSmoothness L1 L2) := by
  let pairLinear :
      ((i : Fin 2) → two_block_alternating_minimization_space E1 E2 i) →ₗ[ℝ] E1 × E2 :=
    { toFun := fun x ↦ (x 0, x 1)
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro a x
        rfl }
  have hobjective_eq :
      ∀ z : ((i : Fin 2) → two_block_alternating_minimization_space E1 E2 i),
        ((twoBlockAlternatingMinimizationSmoothTerm f).toEReal +
          separableSum (twoBlockAlternatingMinimizationPenalties g1 g2)) z =
          two_block_alternating_minimization_objective f.toEReal g1 g2 (z 0, z 1) := by
    intro z
    -- Normalize the `Fin 2` composite objective to its pair representation.
    simp [Pi.add_apply, twoBlockAlternatingMinimizationSmoothTerm,
      twoBlockAlternatingMinimizationPenalties, separableSum]
    have hcase :
        Fin.cases g1 (fun _ ↦ g2) (1 : Fin 2) (z 1) = g2 (z 1) := by
      change g2 (z 1) = g2 (z 1)
      rfl
    rw [hcase]
    change (f (z 0, z 1) : EReal) + (g1 (z 0) + g2 (z 1)) =
      ((f (z 0, z 1) : EReal) + g1 (z 0)) + g2 (z 1)
    exact (add_assoc (f (z 0, z 1) : EReal) (g1 (z 0)) (g2 (z 1))).symm
  have hnorm_eq :
      ∀ x y : ((i : Fin 2) → two_block_alternating_minimization_space E1 E2 i),
        ‖x - y‖ = ‖((x 0, x 1) : E1 × E2) - ((y 0, y 1) : E1 × E2)‖ := by
    intro x y
    -- On two coordinates, the `Fin 2` sup norm is exactly the product max norm.
    rw [Pi.norm_def, Prod.norm_def]
    simp only [Pi.sub_apply]
    have hsup :
        Finset.univ.sup (fun b : Fin 2 ↦ ‖x b - y b‖₊) =
          max ‖x 0 - y 0‖₊ ‖x 1 - y 1‖₊ := by
      refine le_antisymm (Finset.sup_le ?_) ?_
      · intro b hb
        fin_cases b
        · exact le_max_left _ _
        · exact le_max_right _ _
      · refine max_le ?_ ?_
        · exact
            Finset.le_sup
              (s := Finset.univ)
              (f := fun b : Fin 2 ↦ ‖x b - y b‖₊)
              (by simp)
        · exact
            Finset.le_sup
              (s := Finset.univ)
              (f := fun b : Fin 2 ↦ ‖x b - y b‖₊)
              (by simp)
    calc
      ↑(Finset.univ.sup (fun b : Fin 2 ↦ ‖x b - y b‖₊)) =
          ↑(max ‖x 0 - y 0‖₊ ‖x 1 - y 1‖₊) := by
            exact congrArg (fun t : NNReal ↦ (t : ℝ)) hsup
      _ = max ‖x 0 - y 0‖ ‖x 1 - y 1‖ := rfl
  refine
    { g_proper := by
        -- Build the aggregate `Fin 2` penalty from the two block penalties.
        refine separableSum_proper (twoBlockAlternatingMinimizationPenalties g1 g2)
          (hf_proper := ?_)
        intro i
        fin_cases i
        · simpa [twoBlockAlternatingMinimizationPenalties] using! h.g1_proper
        · simpa [twoBlockAlternatingMinimizationPenalties] using! h.g2_proper
      g_closed := by
        -- The same blockwise packaging yields lower semicontinuity of the separable sum.
        refine separableSum_closed (twoBlockAlternatingMinimizationPenalties g1 g2) ?_
        intro i
        fin_cases i
        · simpa [twoBlockAlternatingMinimizationPenalties] using! h.g1_closed
        · simpa [twoBlockAlternatingMinimizationPenalties] using! h.g2_closed
      g_convex := by
        -- Convexity of the aggregate penalty is inherited coordinatewise from `g₁` and `g₂`.
        refine
          separableSum_convex
            (twoBlockAlternatingMinimizationPenalties g1 g2)
            (fun i ↦ ?_)
            (fun i ↦ ?_)
        · fin_cases i
          · simpa [twoBlockAlternatingMinimizationPenalties] using! h.g1_proper
          · simpa [twoBlockAlternatingMinimizationPenalties] using! h.g2_proper
        · fin_cases i
          · simpa [twoBlockAlternatingMinimizationPenalties] using! h.g1_convex
          · simpa [twoBlockAlternatingMinimizationPenalties] using! h.g2_convex
      f_convex := by
        -- Transport convexity of the pair smooth term along the coordinate projection map.
        simpa [twoBlockAlternatingMinimizationSmoothTerm, Function.comp, pairLinear] using!
          h.f_convex.comp_linearMap pairLinear
      f_smooth := hfull_smooth
      optimal_set_eq := by
        ext z
        change
          (z 0, z 1) ∈ XStar ↔
            z ∈
              unconstrained_problem_solutions
                ((twoBlockAlternatingMinimizationSmoothTerm f).toEReal +
                  separableSum (twoBlockAlternatingMinimizationPenalties g1 g2))
        constructor
        · intro hz
          have hz_pair :
              (z 0, z 1) ∈
                unconstrained_problem_solutions
                  (two_block_alternating_minimization_objective f.toEReal g1 g2) := by
            simpa [h.optimal_set_eq] using hz
          refine (mem_unconstrained_problem_solutions_iff_forall_le).2 ?_
          intro w
          -- Compare every block vector by translating both objectives back to the pair view.
          simpa [hobjective_eq] using!
            (mem_unconstrained_problem_solutions_iff_forall_le.mp hz_pair) (w 0, w 1)
        · intro hz
          have hz_pair :
              (z 0, z 1) ∈
                unconstrained_problem_solutions
                  (two_block_alternating_minimization_objective f.toEReal g1 g2) := by
            refine (mem_unconstrained_problem_solutions_iff_forall_le).2 ?_
            intro y
            -- Repackage every pair candidate as the canonical `Fin 2` state.
            simpa [hobjective_eq] using!
              (mem_unconstrained_problem_solutions_iff_forall_le.mp hz)
                (two_block_alternating_minimization_state y.1 y.2)
          simpa [h.optimal_set_eq] using hz_pair
      optimal_set_nonempty := by
        rcases h.optimal_set_nonempty with ⟨xStar, hxStar⟩
        -- Lift any optimal pair to its canonical block-vector state.
        refine ⟨two_block_alternating_minimization_state xStar.1 xStar.2, ?_⟩
        simpa [twoBlockAlternatingMinimizationOptimalSet] using! hxStar
      optimal_value_isGLB := by
        constructor
        · rintro _ ⟨z, rfl⟩
          -- Lower bounds transfer immediately through the objective normalization lemma.
          calc
            (FOpt : EReal)
                ≤ two_block_alternating_minimization_objective f.toEReal g1 g2 (z 0, z 1) :=
                  h.optimal_value_isGLB.1 ⟨(z 0, z 1), rfl⟩
            _ =
                ((twoBlockAlternatingMinimizationSmoothTerm f).toEReal +
                  separableSum (twoBlockAlternatingMinimizationPenalties g1 g2)) z :=
              (hobjective_eq z).symm
        · intro b hb
          -- Every pair value is realized by its canonical `Fin 2` state, so any lower bound on the
          -- block-vector range is also a lower bound on the pair range.
          exact h.optimal_value_isGLB.2 <| by
            rintro _ ⟨y, rfl⟩
            simpa [hobjective_eq] using
              hb ⟨two_block_alternating_minimization_state y.1 y.2, rfl⟩
      bounded_sublevel_distance_to_each_optimal_point := by
        intro α
        rcases h.bounded_sublevel_distance_to_each_optimal_point α with ⟨Rα, hRα⟩
        refine ⟨Rα, ?_⟩
        intro x xStar hx hxStar
        have hx_pair :
            two_block_alternating_minimization_objective f.toEReal g1 g2 (x 0, x 1) ≤
              ((α : ℝ) : EReal) := by
          simpa [hobjective_eq] using hx
        have hxStar_pair : (xStar 0, xStar 1) ∈ XStar := by
          simpa [twoBlockAlternatingMinimizationOptimalSet] using hxStar
        -- Transfer the pair radius using equality of the two norms.
        calc
          ‖x - xStar‖ = ‖((x 0, x 1) : E1 × E2) - ((xStar 0, xStar 1) : E1 × E2)‖ :=
            hnorm_eq x xStar
          _ ≤ (Rα : ℝ) := hRα hx_pair hxStar_pair }

/-- The two-block problem supplies the finite-block rate assumptions when global
smoothness of the transported coupling is available as a `Fact`. -/
instance
    instIsAlternatingMinimizationConvexRateProblemOfIsTwoBlockProblem
    [h : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    [hfull_smooth : Fact
      (is_l_smooth_on
        (twoBlockAlternatingMinimizationSmoothTerm f)
        Set.univ
        (twoBlockAlternatingMinimizationGlobalSmoothness L1 L2))] :
    IsAlternatingMinimizationConvexRateProblem
      (twoBlockAlternatingMinimizationSmoothTerm f)
      (twoBlockAlternatingMinimizationPenalties g1 g2)
      (twoBlockAlternatingMinimizationOptimalSet XStar)
      FOpt
      (twoBlockAlternatingMinimizationGlobalSmoothness L1 L2) :=
  TwoBlockConvexRate.toIsAlternatingMinimizationConvexRateProblem h hfull_smooth.1

/-- The uniform bound on distances to all optimizers of a two-block problem bounds the
distance from a positive objective sublevel to the optimal set. -/
theorem bounded_sublevel_distance_to_optimal_set
    (h : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2)
    (α : PosReal) :
    ∃ Rα : PosReal,
      ∀ ⦃y : E1 × E2⦄,
        two_block_alternating_minimization_objective f.toEReal g1 g2 y ≤ ((α : ℝ) : EReal) →
        infDist y XStar ≤ Rα := by
  rcases h.bounded_sublevel_distance_to_each_optimal_point α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro y hy
  rcases h.optimal_set_nonempty with ⟨xStar, hxStar⟩
  refine (infDist_le_dist_of_mem hxStar).trans ?_
  simpa [dist_eq_norm] using hRα hy hxStar

/-- If the initial value lies below a positive level, the radius for that level bounds
distances from the initial sublevel to every optimizer. -/
theorem bounded_initial_sublevel_distance_to_each_optimal_point
    (h : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2)
    {x0 : E1 × E2} {α : PosReal}
    (hx0 :
      two_block_alternating_minimization_objective f.toEReal g1 g2 x0 ≤ ((α : ℝ) : EReal)) :
    ∃ Rα : PosReal,
      ∀ {y xStar : E1 × E2},
        two_block_alternating_minimization_objective f.toEReal g1 g2 y ≤
          two_block_alternating_minimization_objective f.toEReal g1 g2 x0 →
        xStar ∈ XStar →
        ‖y - xStar‖ ≤ (Rα : ℝ) := by
  -- Any point below `F x0` is also below the positive level `α`.
  rcases h.bounded_sublevel_distance_to_each_optimal_point α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro y xStar hy hxStar
  exact hRα (hy.trans hx0) hxStar

/-- If the initial value lies below a positive level, the radius for that level bounds
the distance from each point in the initial sublevel to the optimal set. -/
theorem bounded_initial_sublevel_distance_to_optimal_set
    (h : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2)
    {x0 : E1 × E2} {α : PosReal}
    (hx0 :
      two_block_alternating_minimization_objective f.toEReal g1 g2 x0 ≤ ((α : ℝ) : EReal)) :
    ∃ Rα : PosReal,
      ∀ ⦃y : E1 × E2⦄,
        two_block_alternating_minimization_objective f.toEReal g1 g2 y ≤
          two_block_alternating_minimization_objective f.toEReal g1 g2 x0 →
        infDist y XStar ≤ Rα := by
  rcases TwoBlockConvexRate.bounded_sublevel_distance_to_optimal_set h α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro y hy
  exact hRα (hy.trans hx0)

end TwoBlockConvexRate

end
