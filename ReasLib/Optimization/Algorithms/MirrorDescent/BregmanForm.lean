/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.MirrorDescent.RealIteration
public import ReasLib.Optimization.Problems.ConstrainedProblem
import ReasLib.Analysis.Convex.Distance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import ReasLib.Optimization.Algorithms.MirrorDescent.Iteration
public import ReasLib.Analysis.Optimization.Bregman
public import ReasLib.Optimization.Problems.CompositeProblem
public import ReasLib.Optimization.Proximal.SecondProxObjective
import ReasLib.Analysis.Convex.FunctionScaling
import ReasLib.Optimization.Problems.MirrorC

/-!
# Bregman forms of mirror descent and Mirror-C

The mirror-descent and Mirror-C update objectives can be written, up to an
additive constant, as a linearized step term plus the Bregman distance from
the current iterate, with the scaled composite penalty included for Mirror-C.
The constant cancels in objective comparisons, so the two formulations have
the same feasible minimizers.

An extended-real indicator encodes the feasible set in the mirror-descent
proximal objective. The module also relates Bregman objective comparisons
to support inequalities for the constrained potential.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

@[expose] public section

noncomputable section
open scoped Gradient
universe u
section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The real-valued Mirror-C linear term together with the potential correction equals the
Bregman-form scalar part. -/
lemma mirrorCUpdateBregmanRealIdentity
    (ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ) :
    mirror_c_problem_functional ω xk s t x + (ω x).toReal +
      (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal) =
        t * s x + B[ω] x xk := by
  have hgrad_x :
      inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) x =
        fderiv ℝ (fun y ↦ (ω y).toReal) xk x := by
    -- Read the gradient as the Riesz representative of the Fréchet derivative at `xk`.
    rw [gradient]
    exact
      (InnerProductSpace.toDual_symm_apply
        (𝕜 := ℝ)
        (E := E)
        (x := x)
        (y := fderiv ℝ (fun y ↦ (ω y).toReal) xk))
  -- Expand both owners once, split the Bregman displacement pairing, and cancel the constants.
  rw [mirror_c_problem_functional_apply, bregmanDistance_def, inner_sub_right, ← hgrad_x]
  ring

/-- Adding the constant `⟪∇ω(x^k), x^k⟫ - ω(x^k)` rewrites the Mirror-C update objective in Bregman form
`x ↦ ⟪t s, x⟫ + t g(x) + B_ω(x, x^k)` on `finite_domain ω`. -/
theorem mirror_c_update_objective_add_constant_eq_bregman_form
    (g ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ) :
    Set.EqOn
      (fun x ↦
        mirror_c_update_objective g ω xk s t x +
          Real.toEReal (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal))
      (fun x ↦
        Real.toEReal (t * s x) + (t : EReal) * g x + Real.toEReal (B[ω] x xk))
      (finite_domain ω) := by
  intro x hx
  have hx_eff : x ∈ effective_domain ω := (mem_finite_domain.mp hx).1
  have hx_ne_top : ω x ≠ ⊤ := (mem_effective_domain.mp hx_eff).ne
  have hx_ne_bot : ω x ≠ ⊥ := (mem_finite_domain.mp hx).2
  have hx_real :
      ω x = Real.toEReal ((ω x).toReal) := by
    -- On `finite_domain ω`, the potential value is represented by its real part.
    simpa using (EReal.coe_toReal hx_ne_top hx_ne_bot).symm
  have hreal :
      mirror_c_problem_functional ω xk s t x + (ω x).toReal +
        (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal) =
          t * s x + B[ω] x xk :=
    mirrorCUpdateBregmanRealIdentity (ω := ω) (xk := xk) (x := x) (s := s) (t := t)
  -- Replace the finite `ω x` value by its real cast, then lift the scalar identity to `EReal`.
  dsimp
  rw [hx_real]
  simpa [mirror_c_problem_functional_apply, EReal.coe_add, add_assoc, add_left_comm, add_comm]
    using
    congrArg (fun r : ℝ ↦ (r : EReal) + (t : EReal) * g x) hreal

/-- Evaluating the shifted update objective at `x` yields the explicit Bregman-form
integrand, provided `x ∈ finite_domain ω`. This is the pointwise companion to
`mirror_c_update_objective_add_constant_eq_bregman_form`. -/
theorem mirror_c_update_objective_add_constant_eq_bregman_form_apply
    (g ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ)
    (hx : x ∈ finite_domain ω) :
    mirror_c_update_objective g ω xk s t x +
      Real.toEReal (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal) =
      Real.toEReal (t * s x) + (t : EReal) * g x + Real.toEReal (B[ω] x xk) := by
  simpa using
    mirror_c_update_objective_add_constant_eq_bregman_form g ω xk s t hx

-- Mathlib recall used here: `isMinOn_iff` only compares values on the minimization set; it does
-- not by itself record that the chosen minimizer belongs to that set.
--
-- Proof sketch: rewrite the equation-(9.33) objective pointwise using
-- `mirror_c_update_objective_add_constant_eq_bregman_form_apply`; then the constant shift leaves
-- minimizers unchanged on the finite-valued part of `ω`. Because `B[ω]` totalizes `toReal`,
-- restricting both objectives to `finite_domain ω` is the source-faithful equation-(9.33) owner.
-- To compare `IsMinOn` across that `EqOn`, the candidate point must also lie in `finite_domain ω`;
-- otherwise the two objectives can disagree at the witness itself and create spurious minimizers.
/-- Rewriting the linearized Mirror-C update objective in Bregman form preserves the
set of minimizers on the finite-valued domain of `ω`, provided the chosen minimizer itself lies in
that domain. -/
theorem isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form
    (g ω : E → EReal) (xk xNext : E) (s : StrongDual ℝ E) (t : ℝ)
    (hxNext : xNext ∈ finite_domain ω) :
    IsMinOn (mirror_c_update_objective g ω xk s t) (finite_domain ω) xNext ↔
      IsMinOn
        (fun x ↦ Real.toEReal (t * s x) + (t : EReal) * g x + Real.toEReal (B[ω] x xk))
        (finite_domain ω) xNext := by
  let c : ℝ :=
    inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal
  constructor
  · intro h
    rw [isMinOn_iff] at h ⊢
    intro y hy
    have hxEq :
        mirror_c_update_objective g ω xk s t xNext + (c : EReal) =
          Real.toEReal (t * s xNext) + (t : EReal) * g xNext +
            Real.toEReal (B[ω] xNext xk) := by
      -- Rewrite the objective at the candidate point by the finite-domain bridge.
      simpa [c] using
        mirror_c_update_objective_add_constant_eq_bregman_form_apply
          (g := g) (ω := ω) (xk := xk) (x := xNext) (s := s) (t := t) hxNext
    have hyEq :
        mirror_c_update_objective g ω xk s t y + (c : EReal) =
          Real.toEReal (t * s y) + (t : EReal) * g y + Real.toEReal (B[ω] y xk) := by
      -- The same bridge applies to every comparison point in `finite_domain ω`.
      simpa [c] using
        mirror_c_update_objective_add_constant_eq_bregman_form_apply
          (g := g) (ω := ω) (xk := xk) (x := y) (s := s) (t := t) hy
    -- Adding the same finite constant preserves the minimizing inequality.
    have hshift :
        mirror_c_update_objective g ω xk s t xNext + (c : EReal) ≤
          mirror_c_update_objective g ω xk s t y + (c : EReal) := by
      simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right (h y hy) (c : EReal)
    rw [hxEq, hyEq] at hshift
    exact hshift
  · intro h
    rw [isMinOn_iff] at h ⊢
    intro y hy
    have hxEq :
        mirror_c_update_objective g ω xk s t xNext + (c : EReal) =
          Real.toEReal (t * s xNext) + (t : EReal) * g xNext +
            Real.toEReal (B[ω] xNext xk) := by
      -- Reuse the same pointwise bridge at the candidate point.
      simpa [c] using
        mirror_c_update_objective_add_constant_eq_bregman_form_apply
          (g := g) (ω := ω) (xk := xk) (x := xNext) (s := s) (t := t) hxNext
    have hyEq :
        mirror_c_update_objective g ω xk s t y + (c : EReal) =
          Real.toEReal (t * s y) + (t : EReal) * g y + Real.toEReal (B[ω] y xk) := by
      -- Reuse the same pointwise bridge at the comparison point.
      simpa [c] using
        mirror_c_update_objective_add_constant_eq_bregman_form_apply
          (g := g) (ω := ω) (xk := xk) (x := y) (s := s) (t := t) hy
    have hshift :
        mirror_c_update_objective g ω xk s t xNext + (c : EReal) ≤
          mirror_c_update_objective g ω xk s t y + (c : EReal) := by
      -- Rewrite the Bregman-form inequality back to the source-facing owner.
      rw [hxEq, hyEq]
      exact h y hy
    exact (EReal.addLECancellable_coe c).add_le_add_iff_right.mp hshift

/-- On the finite domain of the potential, a candidate minimizes the linearized Mirror-C
objective exactly when it minimizes the Bregman-form objective. -/
theorem isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form_of_mem
    (g ω : E → EReal) (xk xNext : E) (s : StrongDual ℝ E) (t : ℝ)
    (hxNext : xNext ∈ finite_domain ω) :
    IsMinOn (mirror_c_update_objective g ω xk s t) (finite_domain ω) xNext ↔
      IsMinOn
        (fun x ↦ Real.toEReal (t * s x) + (t : EReal) * g x + Real.toEReal (B[ω] x xk))
        (finite_domain ω) xNext := by
  
  simpa using
    isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form
      (g := g) (ω := ω) (xk := xk) (xNext := xNext) (s := s) (t := t) hxNext

variable {f g ω : E → EReal} {XStar : Set E} {FOpt σ : ℝ}
variable {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}

/-- The additive three-point Bregman identity at successive Mirror-C iterates, with an arbitrary
comparison point. -/
lemma mirrorCThreePointAddForm
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (n : ℕ) (u : E) :
    inner ℝ
        ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
        (u - x (n + 1)) +
      B[ω] u (x n) =
    B[ω] u (x (n + 1)) + B[ω] (x (n + 1)) (x n) := by
  exact bregmanDistance_three_point_add ω u (x (n + 1)) (x n)

/-- The penalty in the Bregman form of a Mirror-C step, obtained by scaling `g` by the step
and adding the lifted linear functional `u ↦ step * sn u`. -/
@[expose] def mirrorCLinearPenalty (g : E → EReal) (sn : StrongDual ℝ E) (step : ℝ) : E → EReal :=
  fun u ↦ (((step * sn u : ℝ) : EReal) + (step : EReal) * g u)

/-- The Mirror-C penalty evaluates to the sum of the lifted scaled linear term and the
scaled extended-real penalty. -/
theorem mirrorCLinearPenalty_apply (g : E → EReal) (sn : StrongDual ℝ E)
    (step : ℝ) (u : E) :
    mirrorCLinearPenalty g sn step u = ((step * sn u : ℝ) : EReal) + (step : EReal) * g u :=
  rfl

/-- A Mirror-C update globally minimizes the second-prox objective formed from the step
penalty, the Bregman potential, and the current iterate. -/
lemma mirrorCStepBregmanForm_isMinOn
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (n : ℕ) :
    IsMinOn (secondProxObjective (mirrorCLinearPenalty g (s n) (t n)) ω (x n))
      Set.univ (x (n + 1)) := by
  have hxnext_finite : x (n + 1) ∈ finite_domain ω := by
    exact mem_finite_domain.mpr
      ⟨hω.subset_effective_domain (h_traj.mem_effective_domain (n + 1)), hω.ne_bot _⟩
  have horig :
      IsMinOn (mirror_c_update_objective g ω (x n) (s n) (t n))
        (finite_domain ω) (x (n + 1)) := by
    rw [isMinOn_iff]
    intro y hy
    exact (isMinOn_iff.mp (h_traj.isMinOn n)) y (Set.mem_univ y)
  have hbregman :=
    (isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form
      g ω (x n) (x (n + 1)) (s n) (t n) hxnext_finite).mp horig
  rw [isMinOn_univ_iff]
  intro y
  by_cases hy_finite : y ∈ finite_domain ω
  · simpa [SecondProxObjective.apply, mirrorCLinearPenalty, add_assoc] using
      (isMinOn_iff.mp hbregman y hy_finite)
  · have hy_not_g : y ∉ effective_domain g := by
      intro hyg
      exact hy_finite (mem_finite_domain.mpr ⟨hω.subset_effective_domain hyg, hω.ne_bot _⟩)
    have hgy_top : g y = ⊤ := by
      exact top_unique (le_of_not_gt (by simpa [mem_effective_domain] using hy_not_g))
    have hscaled_top : ((t n : ℝ) : EReal) * g y = ⊤ := by
      rw [hgy_top]
      exact EReal.coe_mul_top_of_pos (h_traj.stepsize_pos n)
    have hright_top :
        secondProxObjective (mirrorCLinearPenalty g (s n) (t n)) ω (x n) y = ⊤ := by
      rw [SecondProxObjective.apply, mirrorCLinearPenalty, hscaled_top]
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    rw [hright_top]
    exact le_top

/-- A positive Mirror-C step preserves the effective domain of the penalty when it is scaled
and perturbed by the finite linear term. -/
lemma mirrorCLinearPenalty_effectiveDomain_eq
    (g : E → EReal) (sn : StrongDual ℝ E) {step : ℝ} (hstep : 0 < step) :
    effective_domain (mirrorCLinearPenalty g sn step) = effective_domain g := by
  rw [show mirrorCLinearPenalty g sn step =
    (fun u ↦ (((step • sn) u : ℝ) : EReal) + (step : EReal) * g u) by rfl,
    MirrorC.effective_domain_add_toEReal_linear]
  ext u
  rw [mem_effective_domain, mem_effective_domain]
  constructor
  · intro hu
    by_contra hgu
    have htop : g u = ⊤ := top_unique (le_of_not_gt hgu)
    rw [htop, EReal.coe_mul_top_of_pos hstep] at hu
    exact (lt_irrefl ⊤) hu
  · intro hu
    have hstep_nonneg : (0 : EReal) ≤ (step : ℝ) := by
      exact_mod_cast hstep.le
    exact lt_top_iff_ne_top.mpr ((EReal.mul_ne_top _ _).2
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inl hstep_nonneg,
        Or.inl (EReal.coe_ne_top _), Or.inr hu.ne⟩)

/-- On the effective domain of a proper penalty, the real value of its Mirror-C perturbation
is the sum of the scaled linear evaluation and the scaled real penalty value. -/
lemma mirrorCLinearPenalty_toReal_eq
    (hg_proper : IsProperExtendedRealFunction g) (sn : StrongDual ℝ E)
    {step : ℝ} (hstep : 0 < step) {u : E} (hu : u ∈ effective_domain g) :
    (mirrorCLinearPenalty g sn step u).toReal =
      step * sn u + step * (g u).toReal := by
  have hstep_nonneg : (0 : EReal) ≤ (step : ℝ) := by
    exact_mod_cast hstep.le
  have hscaled_top : (step : EReal) * g u ≠ ⊤ := by
    exact
      (EReal.mul_ne_top _ _).2
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inl hstep_nonneg,
          Or.inl (EReal.coe_ne_top _), Or.inr (mem_effective_domain.mp hu).ne⟩
  have hscaled_bot : (step : EReal) * g u ≠ ⊥ := by
    exact
      (EReal.mul_ne_bot _ _).2
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hg_proper.ne_bot u),
          Or.inl (EReal.coe_ne_top _), Or.inl hstep_nonneg⟩
  -- Expand the finite extended-real sum and convert each summand through `toReal`.
  rw [mirrorCLinearPenalty, EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    hscaled_top hscaled_bot]
  simp [EReal.toReal_mul]

/-- For a composite convex minimization problem and a positive step, the Mirror-C linear
perturbation of the scaled penalty is proper and convex. -/
lemma mirrorCLinearPenaltyData
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    (sn : StrongDual ℝ E) {step : ℝ} (hstep : 0 < step) :
    IsProperExtendedRealFunction (mirrorCLinearPenalty g sn step) ∧
      is_convex_function (mirrorCLinearPenalty g sn step) := by
  let μ : PosReal := ⟨step, hstep⟩
  have hproper : IsProperExtendedRealFunction ((μ : EReal) • g) :=
    scaled_function_proper_of_pos g μ h_problem.g_proper
  have hconvex : is_convex_function ((μ : EReal) • g) :=
    scaled_function_convex_of_pos g μ h_problem.g_proper h_problem.g_convex
  exact ⟨MirrorC.isProper_add_toEReal_linear (step • sn) hproper,
    MirrorC.isConvexFunction_add_toEReal_linear (step • sn) hconvex hproper⟩

end

end

noncomputable section

open scoped Gradient
open ReasLib.Optimization.Algorithms

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
variable {g : ℕ → E} {t : ℕ → ℝ}

/-- The finite linear cost with direction `step • grad` plus the extended-real indicator of `C`. -/
def mirrorDescentLinearIndicator (C : Set E) (grad : E) (step : ℝ) : E → EReal :=
  fun u ↦ (((inner ℝ (step • grad) u : ℝ) : EReal) + (δ_ C) u)

/-- The linear-plus-indicator penalty of a constrained convex problem is proper and convex,
and its effective domain is the feasible set `C`. -/
lemma mirrorDescentLinearIndicatorData
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt) (k : ℕ) :
    IsProperExtendedRealFunction (mirrorDescentLinearIndicator C (g k) (t k)) ∧
      is_convex_function (mirrorDescentLinearIndicator C (g k) (t k)) ∧
      effective_domain (mirrorDescentLinearIndicator C (g k) (t k)) = C := by
  have hlinearConvex :
      ConvexOn ℝ Set.univ (fun u : E ↦ inner ℝ (t k • g k) u) := by
    -- The real-valued linear form is affine, hence convex on all of `E`.
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    refine le_of_eq ?_
    simp [smul_eq_mul, inner_add_right, inner_smul_right]
  have hlinearConvexEReal :
      is_convex_function (fun u : E ↦ (((inner ℝ (t k • g k) u : ℝ) : EReal))) :=
    Function.toEReal_isConvexFunction hlinearConvex
  have hlinear_ne_bot :
      ∀ u : E, (((inner ℝ (t k • g k) u : ℝ) : EReal)) ≠ ⊥ := by
    intro u
    simp
  have hindicatorConvex :
      is_convex_function (δ_ C) :=
    extendedIndicator_isConvexFunction_of_convex C h_problem.feasible_convex
  have hindicator_ne_bot :
      ∀ u : E, (δ_ C) u ≠ ⊥ := by
    intro u
    by_cases hu : u ∈ C <;> simp [hu]
  constructor
  · constructor
    · intro u
      by_cases hu : u ∈ C
      · simp [mirrorDescentLinearIndicator, hu]
      · simp [mirrorDescentLinearIndicator, hu]
    · rcases h_problem.feasible_nonempty with ⟨u, huC⟩
      refine ⟨u, ?_⟩
      -- Any feasible point makes the indicator vanish, so the linear term is finite there.
      simp [mirrorDescentLinearIndicator, huC]
  constructor
  · -- Combine convexity of the linear lift with convexity of the feasible-set indicator.
    simpa [mirrorDescentLinearIndicator, Pi.add_apply] using
      is_convex_function_pointwise_add
        hlinearConvexEReal hindicatorConvex hlinear_ne_bot hindicator_ne_bot
  · -- Outside `C` the indicator is `⊤`, and on `C` only the finite linear term remains.
    ext u
    by_cases hu : u ∈ C <;> simp [mirrorDescentLinearIndicator, hu, effective_domain]

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f ω : E → EReal} {C : Set E}
variable {x g : ℕ → E} {t : ℕ → ℝ}

/-- At a feasible point, the finite second-prox objective equals the real mirror-descent update
objective plus an offset depending only on the potential and base point `x`. -/
lemma mirrorDescentSecondProxObjective_eq_update_plusConst_of_mem
    (ω : E → EReal) (C : Set E) (x grad y : E) (step : ℝ) (_hy : y ∈ C) :
    inner ℝ (step • grad) y + B[ω] y x =
      MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) x grad step y +
        (inner ℝ (∇ (fun z ↦ (ω z).toReal) x) x - (ω x).toReal) := by
  -- Expanding the Bregman term exposes the mirror-descent objective plus the fixed offset.
  rw [MirrorDescent.mirror_descent_update_objective_apply, bregmanDistance_def]
  rw [inner_sub_right, inner_sub_left]
  ring

/-- The next mirror-descent iterate minimizes the second-prox objective on the whole space
when the linear cost includes the feasible-set indicator. -/
lemma mirrorDescentSecondProxObjective_isMinOnUniv
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) :
    IsMinOn (secondProxObjective (mirrorDescentLinearIndicator C (g k) (t k)) ω (x k))
      Set.univ (x (k + 1)) := by
  rw [isMinOn_univ_iff]
  intro y
  rw [SecondProxObjective.apply, SecondProxObjective.apply]
  by_cases hy : y ∈ C
  · -- On feasible points, both objectives differ by the same constant, so the trajectory
    -- minimizer transfers directly.
    let c : ℝ :=
      inner ℝ (∇ (fun z ↦ (ω z).toReal) (x k)) (x k) - (ω (x k)).toReal
    have hxNext : x (k + 1) ∈ C := h_traj.mem_feasible_set (k + 1)
    have hmin :
        MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) (x (k + 1)) ≤
          MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y :=
      (isMinOn_iff.mp (h_traj.isMinOn k)) y hy
    have hxNext_eq :
        mirrorDescentLinearIndicator C (g k) (t k) (x (k + 1)) + B[ω] (x (k + 1)) (x k) =
          (((MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)
              (x (k + 1)) + c : ℝ)) : EReal) := by
      calc
        mirrorDescentLinearIndicator C (g k) (t k) (x (k + 1)) + B[ω] (x (k + 1)) (x k)
            = ((((inner ℝ (t k • g k) (x (k + 1)) : ℝ)) : EReal) +
                B[ω] (x (k + 1)) (x k)) := by
                  simp [mirrorDescentLinearIndicator, hxNext]
        _ = (((inner ℝ (t k • g k) (x (k + 1)) +
                B[ω] (x (k + 1)) (x k) : ℝ)) : EReal) := by
              rw [← EReal.coe_add]
        _ = (((MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)
                (x (k + 1)) + c : ℝ)) : EReal) := by
              rw [mirrorDescentSecondProxObjective_eq_update_plusConst_of_mem
                (ω := ω) (C := C) (x := x k) (grad := g k) (y := x (k + 1)) (step := t k) hxNext]
    have hy_eq :
        mirrorDescentLinearIndicator C (g k) (t k) y + B[ω] y (x k) =
          (((MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y +
              c : ℝ)) : EReal) := by
      calc
        mirrorDescentLinearIndicator C (g k) (t k) y + B[ω] y (x k)
            = ((((inner ℝ (t k • g k) y : ℝ)) : EReal) + B[ω] y (x k)) := by
                  simp [mirrorDescentLinearIndicator, hy]
        _ = (((inner ℝ (t k • g k) y + B[ω] y (x k) : ℝ)) : EReal) := by
              rw [← EReal.coe_add]
        _ = (((MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y +
                c : ℝ)) : EReal) := by
              rw [mirrorDescentSecondProxObjective_eq_update_plusConst_of_mem
                (ω := ω) (C := C) (x := x k) (grad := g k) (y := y) (step := t k) hy]
    have hminE :
        (((MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)
            (x (k + 1)) + c : ℝ)) : EReal) ≤
          (((MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y +
              c : ℝ)) : EReal) := by
      exact EReal.coe_le_coe_iff.mpr (by linarith [hmin])
    calc
      mirrorDescentLinearIndicator C (g k) (t k) (x (k + 1)) + B[ω] (x (k + 1)) (x k)
          = (((MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)
                (x (k + 1)) + c : ℝ)) : EReal) := hxNext_eq
      _ ≤ (((MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y +
                c : ℝ)) : EReal) := hminE
      _ = mirrorDescentLinearIndicator C (g k) (t k) y + B[ω] y (x k) := hy_eq.symm
  · -- Outside `C`, the indicator is `⊤`, so the second-prox objective is automatically larger.
    have hy_top : mirrorDescentLinearIndicator C (g k) (t k) y = ⊤ := by
      simp [mirrorDescentLinearIndicator, hy]
    have hright_top :
        (mirrorDescentLinearIndicator C (g k) (t k) y + B[ω] y (x k) : EReal) = ⊤ := by
      rw [hy_top]
      simpa using EReal.top_add_of_ne_bot (EReal.coe_ne_bot (B[ω] y (x k)))
    calc
      mirrorDescentLinearIndicator C (g k) (t k) (x (k + 1)) + B[ω] (x (k + 1)) (x k) ≤ ⊤ := le_top
      _ = mirrorDescentLinearIndicator C (g k) (t k) y + B[ω] y (x k) := hright_top.symm

end

end

noncomputable section

namespace ReasLib.Optimization.Algorithms.MirrorDescent

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ω : E → EReal} {C : Set E} {σ : ℝ} {xk xNext gradf : E} {t : ℝ}

/-- Adding the constant `⟪∇ω(xk), xk⟫ - ω(xk)`, computed from the real part of `ω`,
to the one-step mirror-descent objective gives the linear step term plus the Bregman
distance from `xk` at every evaluation point. -/
theorem mirror_descent_update_objective_add_constant_eq_bregman_form
    (ω : E → EReal) (xk gradf : E) (t : ℝ) :
    (fun x ↦
      mirror_descent_update_objective (fun y ↦ (ω y).toReal) xk gradf t x +
        (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal)) =
      fun x ↦ inner ℝ (t • gradf) x + B[ω] x xk := by
  funext x
  rw [ReasLib.Optimization.Algorithms.MirrorDescent.mirror_descent_update_objective_apply,
    bregmanDistance_def, inner_sub_left, inner_sub_right]
  ring

/-- The one-step mirror-descent objective and its Bregman form have the same
feasible minimizers on `C`. -/
theorem isMinOn_mirror_descent_update_objective_iff_isMinOn_bregman_form
    (ω : E → EReal) (C : Set E) (xk xNext gradf : E) (t : ℝ) :
    (xNext ∈ C ∧
      IsMinOn (mirror_descent_update_objective (fun y ↦ (ω y).toReal) xk gradf t) C xNext) ↔
      (xNext ∈ C ∧ IsMinOn (fun x ↦ inner ℝ (t • gradf) x + B[ω] x xk) C xNext) := by
  rw [← mirror_descent_update_objective_add_constant_eq_bregman_form ω xk gradf t]
  simp only [isMinOn_iff, add_le_add_iff_right]

/-- At a feasible point `x`, the Bregman-form mirror objective equals the real part of
`ω + δ_ C` minus the pairing with `∇ω(xk) - t • gradf`, up to the constant
`⟪∇ω(xk), xk⟫ - ω(xk)` computed from the real part of `ω`. -/
lemma bregmanObjective_eq_constrainedPotential_minus_pairing
    {x : E} (hx : x ∈ C) :
    inner ℝ (t • gradf) x + B[ω] x xk =
      ((ω + δ_ C) x).toReal -
        inner ℝ (∇ (fun y ↦ (ω y).toReal) xk - t • gradf) x +
        (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal) := by
  -- Expand the Bregman distance and collect the `x`-dependent terms into one pairing.
  rw [bregmanDistance_def, toReal_addIndicator_eq_of_mem (ω := ω) (C := C) (xk := x) hx]
  rw [inner_sub_right, inner_sub_left]
  ring

/-- For a Bregman potential and two feasible points, the extended-real support-gap
inequality for `ω + δ_ C` is equivalent to the comparison of their Bregman-form
mirror-descent objective values. -/
lemma constrainedPotentialGap_iff_bregmanComparison
    (hω : IsBregmanPotentialOn ω C σ)
    {y : E} (hxNext : xNext ∈ C) (hy : y ∈ C) :
    (((inner ℝ (∇ (fun z ↦ (ω z).toReal) xk - t • gradf) (y - xNext) : ℝ)) : EReal) ≤
        (ω + δ_ C) y - (ω + δ_ C) xNext ↔
      inner ℝ (t • gradf) xNext + B[ω] xNext xk ≤ inner ℝ (t • gradf) y + B[ω] y xk := by
  let fTilde : E → EReal := ω + δ_ C
  let g0 : E := ∇ (fun z ↦ (ω z).toReal) xk - t • gradf
  have hxNext_eff : xNext ∈ effective_domain fTilde := by
    simpa [fTilde, hω.effectiveDomain_add_indicator] using hxNext
  have hy_eff : y ∈ effective_domain fTilde := by
    simpa [fTilde, hω.effectiveDomain_add_indicator] using hy
  have hneBot (z : E) : fTilde z ≠ ⊥ :=
    add_extendedIndicator_apply_ne_bot ω C hω.toIsProperExtendedRealFunction.ne_bot z
  have hxNext_val : fTilde xNext = ((fTilde xNext).toReal : EReal) :=
    (EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hxNext_eff)) (hneBot xNext)).symm
  have hy_val : fTilde y = ((fTilde y).toReal : EReal) :=
    (EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hy_eff)) (hneBot y)).symm
  have hgap_real :
      inner ℝ g0 (y - xNext) ≤ (fTilde y).toReal - (fTilde xNext).toReal ↔
        inner ℝ (t • gradf) xNext + B[ω] xNext xk ≤ inner ℝ (t • gradf) y + B[ω] y xk := by
    have hxEq :
        inner ℝ (t • gradf) xNext + B[ω] xNext xk =
          (fTilde xNext).toReal - inner ℝ g0 xNext +
            (inner ℝ (∇ (fun z ↦ (ω z).toReal) xk) xk - (ω xk).toReal) := by
      simpa [fTilde, g0] using
        bregmanObjective_eq_constrainedPotential_minus_pairing
          (ω := ω) (C := C) (xk := xk) (gradf := gradf) (t := t) hxNext
    have hyEq :
        inner ℝ (t • gradf) y + B[ω] y xk =
          (fTilde y).toReal - inner ℝ g0 y +
            (inner ℝ (∇ (fun z ↦ (ω z).toReal) xk) xk - (ω xk).toReal) := by
      simpa [fTilde, g0] using
        bregmanObjective_eq_constrainedPotential_minus_pairing
          (ω := ω) (C := C) (xk := xk) (gradf := gradf) (t := t) hy
    have hinner_sub : inner ℝ g0 (y - xNext) = inner ℝ g0 y - inner ℝ g0 xNext := by
      rw [inner_sub_right]
    constructor
    · intro hgap
      linarith
    · intro hcompare
      linarith
  have hgap_ereal :
      (((inner ℝ g0 (y - xNext) : ℝ)) : EReal) ≤ fTilde y - fTilde xNext ↔
        inner ℝ g0 (y - xNext) ≤ (fTilde y).toReal - (fTilde xNext).toReal := by
    constructor
    · intro hgap
      have hgap' :
          (((inner ℝ g0 (y - xNext) : ℝ)) : EReal) ≤
            ((((fTilde y).toReal - (fTilde xNext).toReal : ℝ)) : EReal) := by
        rw [hy_val, hxNext_val] at hgap
        simpa [EReal.coe_sub] using hgap
      exact EReal.coe_le_coe_iff.mp hgap'
    · intro hgap
      have hgap' :
          (((inner ℝ g0 (y - xNext) : ℝ)) : EReal) ≤
            ((((fTilde y).toReal - (fTilde xNext).toReal : ℝ)) : EReal) :=
        EReal.coe_le_coe hgap
      rw [hy_val, hxNext_val]
      simpa [EReal.coe_sub] using hgap'
  simpa [fTilde, g0] using hgap_ereal.trans hgap_real

end ReasLib.Optimization.Algorithms.MirrorDescent

end
