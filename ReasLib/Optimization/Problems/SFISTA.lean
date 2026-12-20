/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SmoothApproximation
public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
import ReasLib.Topology.Instances.EReal.Function
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Composite objectives for S-FISTA

`IsSFISTAProblem` packages minimization of `f + h + g`, where `f` is smooth and
convex, `h` admits uniform smooth approximations, and `g` is proper, lower
semicontinuous, and convex. It also records bounded sublevel sets and a nonempty
minimizer set at a finite optimal value.

Replacing `h` by an admissible smoothing preserves bounded sublevel sets because
the approximation error is uniformly at most `β μ`. On a proper space the
smoothed objective attains its minimum and defines a fast proximal-gradient
problem with smoothness bound `Lf + α / μ`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The S-FISTA assumptions for `H = (f.toEReal + h.toEReal) + g`. The function `f` is convex
and globally `Lf`-smooth, `h` is `(α, β)`-smoothable, and `g` is proper, lower semicontinuous
and convex. Every real sublevel set of `H` is bounded, and `XStar` is its nonempty minimizer set
with real optimal value `HOpt`. -/
class IsSFISTAProblem
    (f h : E → ℝ) (g : E → EReal) (XStar : outParam (Set E)) (HOpt : outParam ℝ)
    (Lf : NNReal) (α β : PosReal) : Prop where
  f_convex : ConvexOn ℝ Set.univ f
  f_smooth : is_l_smooth_on f Set.univ Lf
  h_smoothable : is_smoothable h α β
  g_proper : IsProperExtendedRealFunction g
  g_closed : LowerSemicontinuous g
  g_convex : is_convex_function g
  bounded_real_sublevelSets (a : ℝ) :
    Bornology.IsBounded {x | ((f.toEReal + h.toEReal) + g) x ≤ (a : EReal)}
  optimal_set_eq : XStar = unconstrained_problem_solutions ((f.toEReal + h.toEReal) + g)
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB : IsGLB (Set.range ((f.toEReal + h.toEReal) + g)) (HOpt : EReal)

/-- The regularizer in an S-FISTA problem is proper. -/
theorem instIsProperExtendedRealFunctionRightOfIsSFISTAProblem
    {f h : E → ℝ} {g : E → EReal} {XStar : Set E} {HOpt : ℝ}
    {Lf : NNReal} {α β : PosReal}
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β) :
    IsProperExtendedRealFunction g :=
  hproblem.g_proper

/-- The regularizer in an S-FISTA problem is lower semicontinuous. -/
theorem instLowerSemicontinuousRightOfIsSFISTAProblem
    {f h : E → ℝ} {g : E → EReal} {XStar : Set E} {HOpt : ℝ}
    {Lf : NNReal} {α β : PosReal}
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β) :
    LowerSemicontinuous g :=
  hproblem.g_closed

/-- An S-FISTA problem yields a `Fact` witness for lower semicontinuity of the regularizer. -/
theorem instFactLowerSemicontinuousRightOfIsSFISTAProblem
    {f h : E → ℝ} {g : E → EReal} {XStar : Set E} {HOpt : ℝ}
    {Lf : NNReal} {α β : PosReal}
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β) :
    Fact (LowerSemicontinuous g) :=
  ⟨hproblem.g_closed⟩

/-- The regularizer in an S-FISTA problem is convex. -/
theorem instIsConvexFunctionRightOfIsSFISTAProblem
    {f h : E → ℝ} {g : E → EReal} {XStar : Set E} {HOpt : ℝ}
    {Lf : NNReal} {α β : PosReal}
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β) :
    is_convex_function g :=
  hproblem.g_convex

/-- An S-FISTA problem yields a `Fact` witness for convexity of the regularizer. -/
theorem instFactIsConvexFunctionRightOfIsSFISTAProblem
    {f h : E → ℝ} {g : E → EReal} {XStar : Set E} {HOpt : ℝ}
    {Lf : NNReal} {α β : PosReal}
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β) :
    Fact (is_convex_function g) :=
  ⟨hproblem.g_convex⟩

namespace IsSFISTAProblem

section

variable [ProperSpace E]
variable {f h hμ : E → ℝ} {g : E → EReal} {XStar : Set E} {HOpt : ℝ}
variable {Lf : NNReal} {α β μ : PosReal}

/-- The three-term smoothed objective is the fast proximal-gradient objective for the
real-valued smooth term `x ↦ f x + hμ x`. -/
theorem smoothed_objective_eq_fast_prox_objective :
    (f.toEReal + hμ.toEReal) + g = (fun x ↦ f x + hμ x).toEReal + g := by
  ext x
  rfl

/-- The smoothed objective stays proper because the real-valued
terms are finite everywhere and the regularizer `g` is proper. -/
theorem smoothed_objective_is_proper
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β) :
    IsProperExtendedRealFunction ((f.toEReal + hμ.toEReal) + g) := by
  refine ⟨?_, ?_⟩
  · -- No point can have value `-∞` because only the `g`-term could, and properness excludes that.
    intro x
    simp [Pi.add_apply, Function.toEReal, add_assoc, hproblem.g_proper.ne_bot x]
  · -- Any finite point of `g` is also finite for the full smoothed objective.
    rcases hproblem.g_proper.effective_domain_nonempty with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    refine mem_effective_domain.mpr ?_
    have hsum_top : (f x : EReal) + hμ x ≠ ⊤ := by
      exact (EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)).ne
    simpa [Pi.add_apply, Function.toEReal, add_assoc] using
      EReal.add_lt_top hsum_top (mem_effective_domain.mp hx).ne

/-- The smoothed objective is lower semicontinuous because its
real-valued smooth part is continuous and `g` is lower semicontinuous. -/
theorem smoothed_objective_lower_semicontinuous
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β)
    (hhμ : IsSmoothApproximation h hμ α β μ) :
    LowerSemicontinuous ((f.toEReal + hμ.toEReal) + g) := by
  -- The real-valued smooth part is continuous because both summands are globally smooth.
  have hcont : Continuous (fun x ↦ f x + hμ x) := by
    refine continuous_iff_continuousAt.2 ?_
    intro x
    exact (hproblem.f_smooth.1 x (by simp)).continuousAt.add
      ((hhμ.smooth.1 x (by simp)).continuousAt)
  have hsmooth_lsc : LowerSemicontinuous (Function.toEReal (fun x ↦ f x + hμ x)) :=
    Function.toEReal_lowerSemicontinuous_of_continuous hcont
  have hsum_lsc :
      LowerSemicontinuous
        ((fun x ↦ f x + hμ x).toEReal + g) := by
    -- Addition is continuous at every relevant pair because the real-valued lifted term is finite.
    refine hsmooth_lsc.add' hproblem.g_closed ?_
    intro x
    exact EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  simpa [smoothed_objective_eq_fast_prox_objective (f := f) (hμ := hμ) (g := g)] using hsum_lsc

/-- Every real sublevel set of the smoothed objective is bounded,
because smoothing shifts the original objective by at most `β μ`. -/
theorem smoothed_objective_bounded_real_sublevel_sets
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β)
    (hhμ : IsSmoothApproximation h hμ α β μ) :
    ∀ a : ℝ, Bornology.IsBounded {x | ((f.toEReal + hμ.toEReal) + g) x ≤ (a : EReal)} := by
  intro a
  refine Bornology.IsBounded.subset
    (hproblem.bounded_real_sublevelSets (a + (β : ℝ) * (μ : ℝ))) ?_
  intro x hx
  have hcompare :
      ((f.toEReal + h.toEReal) + g) x ≤
        ((f.toEReal + hμ.toEReal) + g) x + (((β : ℝ) * (μ : ℝ) : ℝ) : EReal) := by
    -- Only the `h`/`hμ` slot changes, and `hhμ.upper_le` controls that change uniformly.
    have hupper :
        ((h x : ℝ) : EReal) ≤ (((hμ x + (β : ℝ) * (μ : ℝ) : ℝ) : ℝ) : EReal) := by
      exact_mod_cast hhμ.upper_le x
    calc
      ((f.toEReal + h.toEReal) + g) x
          = ((f x : EReal) + h x) + g x := by
            simp [Pi.add_apply, Function.toEReal, add_assoc]
      _ ≤ ((f x : EReal) + (((hμ x + (β : ℝ) * (μ : ℝ) : ℝ) : EReal))) + g x := by
            have hsum_with_g :
                ((h x : EReal) + g x) ≤
                  ((((hμ x + (β : ℝ) * (μ : ℝ) : ℝ) : EReal)) + g x) := by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_le_add_right hupper (g x)
            have htotal :
                (((h x : EReal) + g x) + f x) ≤
                  ((((hμ x + (β : ℝ) * (μ : ℝ) : ℝ) : EReal) + g x) + f x) := by
              exact add_le_add_left hsum_with_g (f x : EReal)
            simpa [add_assoc, add_left_comm, add_comm] using htotal
      _ = ((f.toEReal + hμ.toEReal) + g) x + (((β : ℝ) * (μ : ℝ) : ℝ) : EReal) := by
            simp [Pi.add_apply, Function.toEReal, add_left_comm, add_comm]
  calc
    ((f.toEReal + h.toEReal) + g) x
        ≤ ((f.toEReal + hμ.toEReal) + g) x + (((β : ℝ) * (μ : ℝ) : ℝ) : EReal) := hcompare
    _ ≤ (a : EReal) + (((β : ℝ) * (μ : ℝ) : ℝ) : EReal) := by
          simpa [add_comm] using
            add_le_add_left hx ((((β : ℝ) * (μ : ℝ) : ℝ) : EReal))
    _ = ((a + (β : ℝ) * (μ : ℝ) : ℝ) : EReal) := by
          simp

omit [ProperSpace E] in
/-- Each real sublevel set of the original objective lies in a closed ball of positive radius
centered at zero. -/
theorem bounded_real_sublevel_radius
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β)
    (a : ℝ) :
    ∃ R : PosReal, ∀ ⦃x : E⦄,
      ((f.toEReal + h.toEReal) + g) x ≤ (a : EReal) → ‖x‖ ≤ (R : ℝ) := by
  rcases (hproblem.bounded_real_sublevelSets a).subset_closedBall_lt 0 (0 : E) with
    ⟨R, hR, hball⟩
  refine ⟨⟨R, hR⟩, ?_⟩
  intro x hx
  simpa [Metric.mem_closedBall, dist_eq_norm] using hball hx

/-- On a proper space, an admissible smoothing `hμ` gives a fast proximal-gradient problem
with smooth term `x ↦ f x + hμ x` and regularizer `g`. The smoothed objective attains a real
optimal value and the smoothness constant is `Lf + α / μ`. -/
theorem toIsFastProximalGradientProblem
    (hproblem : IsSFISTAProblem f h g XStar HOpt Lf α β)
    (hhμ : IsSmoothApproximation h hμ α β μ) :
    ∃ HμOpt : ℝ,
      IsFastProximalGradientProblem (fun x ↦ f x + hμ x) g
        (unconstrained_problem_solutions ((f.toEReal + hμ.toEReal) + g))
        HμOpt
        (Lf + PosReal.toNNReal α / PosReal.toNNReal μ) := by
  let Fμ : E → EReal := (f.toEReal + hμ.toEReal) + g
  -- The smoothed objective satisfies the hypotheses for attainment.
  have hFμ_proper : IsProperExtendedRealFunction Fμ := by
    simpa [Fμ] using smoothed_objective_is_proper
      (f := f) (h := h) (hμ := hμ) (g := g) hproblem
  have hFμ_lsc : LowerSemicontinuous Fμ := by
    simpa [Fμ] using smoothed_objective_lower_semicontinuous
      (f := f) (h := h) (hμ := hμ) (g := g) hproblem hhμ
  have hFμ_bounded : ∀ a : ℝ, Bornology.IsBounded {x | Fμ x ≤ (a : EReal)} := by
    simpa [Fμ] using smoothed_objective_bounded_real_sublevel_sets
      (f := f) (h := h) (hμ := hμ) (g := g) hproblem hhμ
  -- A global minimizer of the smoothed objective exists by bounded real sublevel sets.
  obtain ⟨x, hx, hxmin⟩ :=
    exists_isMinOn_univ_of_bounded_real_sublevelSets Fμ hFμ_proper hFμ_lsc hFμ_bounded
  let HμOpt : ℝ := (Fμ x).toReal
  have hHμOpt_coe : ((HμOpt : ℝ) : EReal) = Fμ x := by
    -- The minimizer lies in the effective domain, so `toReal` is exact at its value.
    exact EReal.coe_toReal (mem_effective_domain.mp hx).ne (hFμ_proper.ne_bot x)
  have h_f_convex : ConvexOn ℝ Set.univ (fun x ↦ f x + hμ x) := by
    -- Convexity of the smoothed smooth term comes from convexity of `f` and of the approximation.
    exact hproblem.f_convex.add hhμ.convex
  have h_f_smooth :
      is_l_smooth_on (fun x ↦ f x + hμ x) Set.univ
        (Lf + PosReal.toNNReal α / PosReal.toNNReal μ) := by
    -- The global smoothness constants of `f` and `hμ` add.
    simpa using is_l_smooth_on.nonneg_weighted_sum
      (gamma1 := 1) (gamma2 := 1) hproblem.f_smooth hhμ.smooth
  have h_optimal_set_eq :
      unconstrained_problem_solutions ((f.toEReal + hμ.toEReal) + g) =
        unconstrained_problem_solutions
          ((fun x ↦ f x + hμ x).toEReal + g) := by
    -- The optimizer set is transported through the normalization of the objective.
    simp [smoothed_objective_eq_fast_prox_objective (f := f) (hμ := hμ) (g := g)]
  have h_optimal_nonempty :
      (unconstrained_problem_solutions ((f.toEReal + hμ.toEReal) + g)).Nonempty := by
    -- The minimizer returned by Weierstrass belongs to the canonical unconstrained solution set.
    exact ⟨x, mem_unconstrained_problem_solutions_iff.mpr hxmin⟩
  have h_optimal_value_isGLB :
      IsGLB
        (Set.range
          ((fun x ↦ f x + hμ x).toEReal + g))
        (HμOpt : EReal) := by
    -- Global minimality identifies the optimum as the greatest lower bound of the range.
    have hglb_smoothed : IsGLB (Set.range Fμ) (HμOpt : EReal) := by
      simpa [hHμOpt_coe] using! hxmin.isGLB (by simp : x ∈ (Set.univ : Set E))
    simpa [Fμ, smoothed_objective_eq_fast_prox_objective (f := f) (hμ := hμ) (g := g)] using
      hglb_smoothed
  have h_fast :
      IsFastProximalGradientProblem (fun x ↦ f x + hμ x) g
        (unconstrained_problem_solutions ((f.toEReal + hμ.toEReal) + g))
        HμOpt
        (Lf + PosReal.toNNReal α / PosReal.toNNReal μ) := by
    -- Assemble the fast proximal-gradient assumptions for the smoothed objective.
    exact
      { g_proper := hproblem.g_proper
        g_closed := hproblem.g_closed
        g_convex := hproblem.g_convex
        f_convex := h_f_convex
        f_smooth := h_f_smooth
        optimal_set_eq := h_optimal_set_eq
        optimal_set_nonempty := h_optimal_nonempty
        optimal_value_isGLB := h_optimal_value_isGLB }
  exact ⟨HμOpt, h_fast⟩

end

end IsSFISTAProblem

end
