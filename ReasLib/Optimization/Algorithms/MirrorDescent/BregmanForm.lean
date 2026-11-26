module

public import ReasLib.Optimization.Algorithms.MirrorDescent.Iteration
public import ReasLib.Analysis.Optimization.Bregman
public import ReasLib.Optimization.Problems.CompositeProblem
public import ReasLib.Optimization.Proximal.SecondProxObjective
import ReasLib.Analysis.Convex.FunctionScaling
import ReasLib.Optimization.Problems.MirrorC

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
