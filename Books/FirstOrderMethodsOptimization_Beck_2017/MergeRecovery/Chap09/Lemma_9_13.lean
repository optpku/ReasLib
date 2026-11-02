import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_11
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_1
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Lemma_9_13
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Lemma_9_4
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Theorem_9_12
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap09.Definition_9_3
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

open scoped Gradient

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f ω : E → EReal} {C XStar : Set E} {fOpt σ : ℝ}
variable {x g : ℕ → E} {t : ℕ → ℝ}

/- Lemma 9.13 is `source-facing`: it is the one-step mirror-descent descent estimate for a concrete
trajectory. The chapter already has the right owners for each ingredient:
- `IsConstrainedConvexProblem` via the Definition 9.1 recall,
- `IsBregmanPotentialOn` and `B[ω]` for Definition 9.2,
- `is_mirror_descent_trajectory` for the generated iterates,
- `bregman_three_point_identity` and the second-prox surface from Chapter 9.
No extra wrapper around the step inequality is mathematically justified here. -/

-- Proof sketch: specialize the trajectory update at step `k`, then apply the second-prox
-- optimality route to the linear-plus-indicator objective attached to that step. Rewrite the
-- resulting inequality with the Bregman identities, bound the intermediate Bregman term below by
-- `σ / 2 * ‖x (k + 1) - x k‖^2`, and absorb the mixed term by the Euclidean Young inequality.
-- Finally substitute `u = xStar` and use optimality of `xStar ∈ XStar` together with the
-- subgradient inequality for `g k`.
/- Helper for Lemma 9.13: the linear-plus-indicator term in the step-`k` second-prox objective. -/
lemma source0_mirrorDescentSecondProxObjective_isMinOnUniv
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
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
        mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) (x (k + 1)) ≤
          mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y :=
      (isMinOn_iff.mp (h_traj.isMinOn k)) y hy
    have hxNext_eq :
        mirrorDescentLinearIndicator C (g k) (t k) (x (k + 1)) + B[ω] (x (k + 1)) (x k) =
          (((mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)
              (x (k + 1)) + c : ℝ)) : EReal) := by
      calc
        mirrorDescentLinearIndicator C (g k) (t k) (x (k + 1)) + B[ω] (x (k + 1)) (x k)
            = ((((inner ℝ (t k • g k) (x (k + 1)) : ℝ)) : EReal) +
                B[ω] (x (k + 1)) (x k)) := by
                  simp [mirrorDescentLinearIndicator, hxNext]
        _ = (((inner ℝ (t k • g k) (x (k + 1)) +
                B[ω] (x (k + 1)) (x k) : ℝ)) : EReal) := by
              rw [← EReal.coe_add]
        _ = (((mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)
                (x (k + 1)) + c : ℝ)) : EReal) := by
              rw [mirrorDescentSecondProxObjective_eq_update_plusConst_of_mem
                (ω := ω) (C := C) (x := x k) (grad := g k) (y := x (k + 1)) (step := t k) hxNext]
    have hy_eq :
        mirrorDescentLinearIndicator C (g k) (t k) y + B[ω] y (x k) =
          (((mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y +
              c : ℝ)) : EReal) := by
      calc
        mirrorDescentLinearIndicator C (g k) (t k) y + B[ω] y (x k)
            = ((((inner ℝ (t k • g k) y : ℝ)) : EReal) + B[ω] y (x k)) := by
                  simp [mirrorDescentLinearIndicator, hy]
        _ = (((inner ℝ (t k • g k) y + B[ω] y (x k) : ℝ)) : EReal) := by
              rw [← EReal.coe_add]
        _ = (((mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y +
                c : ℝ)) : EReal) := by
              rw [mirrorDescentSecondProxObjective_eq_update_plusConst_of_mem
                (ω := ω) (C := C) (x := x k) (grad := g k) (y := y) (step := t k) hy]
    have hminE :
        (((mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)
            (x (k + 1)) + c : ℝ)) : EReal) ≤
          (((mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y +
              c : ℝ)) : EReal) := by
      exact EReal.coe_le_coe_iff.mpr (by linarith [hmin])
    calc
      mirrorDescentLinearIndicator C (g k) (t k) (x (k + 1)) + B[ω] (x (k + 1)) (x k)
          = (((mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)
                (x (k + 1)) + c : ℝ)) : EReal) := hxNext_eq
      _ ≤ (((mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) y +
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

/- Helper for Lemma 9.13: the three-point Bregman identity in add form, written directly in the
normal form consumed by the one-step mirror-descent estimate. -/
lemma source0_mirrorDescent_memSubdifferentialDomain
    (hω : IsBregmanPotentialOn ω C σ)
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) :
    x k ∈ subdifferential_domain ω := by
  -- Extract a lifted subgradient witness and transport it back to the Chapter 9 owner `ω`.
  have hx_domain :
      x k ∈ subdifferential_domain (Function.toEReal (fun y ↦ (ω y).toReal)) :=
    h_traj.mem_subdifferential_domain k
  rw [mem_subdifferential_domain] at hx_domain
  rw [mem_subdifferential_domain]
  rcases hx_domain with ⟨s, hs⟩
  exact ⟨s, mem_subdifferential_of_mem_subdifferential_toReal hω
    (h_traj.mem_feasible_set k) hs⟩

/- Helper for Lemma 9.13: a differentiable convex objective minimized on a convex set has
nonnegative gradient pairing with every feasible displacement. -/
lemma source0_mirrorDescent_stepPairingNext_le_sameBaseDifference_sub_quadratic
    (hω : IsBregmanPotentialOn ω C σ)
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    t k * inner ℝ (g k) (x (k + 1) - u) ≤
      B[ω] u (x k) - B[ω] (x (k + 1)) (x k) -
        (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) := by
  have hxNext : x (k + 1) ∈ C := h_traj.mem_feasible_set (k + 1)
  let c : ℝ := inner ℝ (∇ (fun z ↦ (ω z).toReal) (x k)) (x k) - (ω (x k)).toReal
  have hmin :
      mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) (x (k + 1)) +
          (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) ≤
        mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) u := by
    -- Apply the strong-convex minimizer gap to the trajectory minimizer on the feasible set.
    exact
      strongConvexOn_minimizer_quadratic_bound
        (C := C)
        (σ := σ)
        (F := mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k))
        (mirrorDescentUpdateObjective_strongConvexOn
          (ω := ω) (C := C) (x := x) (g := g) (t := t) hω k)
        hω.sigma_pos hxNext hu (h_traj.isMinOn k)
  have hmin' :
      inner ℝ (t k • g k) (x (k + 1)) + B[ω] (x (k + 1)) (x k) +
          (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) ≤
        inner ℝ (t k • g k) u + B[ω] u (x k) := by
    -- Rewrite the strong-convexity comparison into the Bregman-form objective and cancel
    -- the common constant offset.
    have hxNext_eq :
        inner ℝ (t k • g k) (x (k + 1)) + B[ω] (x (k + 1)) (x k) =
          mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) (x (k + 1)) +
            c :=
      mirrorDescentSecondProxObjective_eq_update_plusConst_of_mem
        (ω := ω) (C := C) (x := x k) (grad := g k) (y := x (k + 1)) (step := t k) hxNext
    have hu_eq :
        inner ℝ (t k • g k) u + B[ω] u (x k) =
          mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) u + c :=
      mirrorDescentSecondProxObjective_eq_update_plusConst_of_mem
        (ω := ω) (C := C) (x := x k) (grad := g k) (y := u) (step := t k) hu
    calc
      inner ℝ (t k • g k) (x (k + 1)) + B[ω] (x (k + 1)) (x k) +
          (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ)
          = mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) (x (k + 1)) +
              c + (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) := by
                rw [hxNext_eq]
      _ ≤ mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) u + c := by
            linarith
      _ = inner ℝ (t k • g k) u + B[ω] u (x k) := by
            rw [hu_eq]
  have hpair :
      t k * inner ℝ (g k) (x (k + 1) - u) =
        inner ℝ (t k • g k) (x (k + 1)) - inner ℝ (t k • g k) u := by
    -- The forward pairing is exactly the difference of the two linearized terms.
    calc
      t k * inner ℝ (g k) (x (k + 1) - u)
          = inner ℝ (t k • g k) (x (k + 1) - u) := by
              simpa using
                (inner_smul_left (g k) (x (k + 1) - u) (t k)).symm
      _ = inner ℝ (t k • g k) (x (k + 1)) - inner ℝ (t k • g k) u := by
            rw [inner_sub_right]
  linarith

/- Helper for Lemma 9.13: each mirror-descent step satisfies the generic comparison-point
inequality before specializing to an optimizer. -/
lemma source0_mirrorDescent_stepPairingNext_le_sameBaseDifference
    (hω : IsBregmanPotentialOn ω C σ)
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    t k * inner ℝ (g k) (x (k + 1) - u) ≤
      B[ω] u (x k) - B[ω] (x (k + 1)) (x k) := by
  -- Route correction: first prove the stronger quadratic comparison, then drop the nonnegative
  -- penalty term to recover the textbook same-base bound.
  have hquadratic :
      t k * inner ℝ (g k) (x (k + 1) - u) ≤
        B[ω] u (x k) - B[ω] (x (k + 1)) (x k) -
          (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) :=
    source0_mirrorDescent_stepPairingNext_le_sameBaseDifference_sub_quadratic
      (f := f) (ω := ω) (C := C) (σ := σ) (x := x) (g := g) (t := t) hω h_traj k hu
  have hpenalty_nonneg : 0 ≤ (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) := by
    -- Strong convexity makes the quadratic penalty nonnegative, so removing it weakens the bound.
    have hnorm_sq_nonneg : 0 ≤ ‖u - x (k + 1)‖ ^ (2 : ℕ) := by positivity
    nlinarith [hω.sigma_pos, hnorm_sq_nonneg]
  linarith

/- Helper for Lemma 9.13: the mixed step-displacement pairing is absorbed by the one-step
Bregman term and the standard Young correction. -/
lemma source0_mirrorDescent_stepDisplacement_le_bregmanCorrection
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) :
    t k * inner ℝ (g k) (x k - x (k + 1)) ≤
      B[ω] (x (k + 1)) (x k) +
        (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) := by
  have hxk : x k ∈ C := h_traj.mem_feasible_set k
  have hxNext : x (k + 1) ∈ C := h_traj.mem_feasible_set (k + 1)
  have hxk_sub : x k ∈ subdifferential_domain ω :=
    source0_mirrorDescent_memSubdifferentialDomain hω h_traj k
  have hB :
      (σ / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) ≤ B[ω] (x (k + 1)) (x k) := by
    -- The Chapter 9 lower quadratic bound controls the one-step Bregman term from below.
    exact bregmanDistance_lower_quadratic_bound hω (x (k + 1)) (x k) hxNext hxk hxk_sub
      (hω_diff (x k) hxk_sub)
  have hpair :
      t k * inner ℝ (g k) (x k - x (k + 1)) ≤
        t k * ‖g k‖ * ‖x k - x (k + 1)‖ := by
    -- First dominate the inner product by the product of norms.
    have hinner : inner ℝ (g k) (x k - x (k + 1)) ≤ ‖g k‖ * ‖x k - x (k + 1)‖ :=
      real_inner_le_norm _ _
    have hstep_nonneg : 0 ≤ t k := le_of_lt (h_traj.stepsize_pos k)
    nlinarith
  have hyoung :
      t k * ‖g k‖ * ‖x k - x (k + 1)‖ ≤
        (σ / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) +
          (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) := by
    -- Apply Young's inequality after normalizing the displacement norm to the Bregman surface.
    have hnorm_rev : ‖x k - x (k + 1)‖ = ‖x (k + 1) - x k‖ := norm_sub_rev _ _
    have hyoung_aux :
        2 * ‖x (k + 1) - x k‖ * (t k * ‖g k‖) ≤
          σ * ‖x (k + 1) - x k‖ ^ (2 : ℕ) + σ⁻¹ * (t k * ‖g k‖) ^ (2 : ℕ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        two_mul_le_add_mul_sq (a := ‖x (k + 1) - x k‖) (b := t k * ‖g k‖) hω.sigma_pos
    have hdouble :
        2 * (t k * ‖g k‖ * ‖x k - x (k + 1)‖) ≤
          2 * ((σ / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) +
            (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ)) := by
      calc
        2 * (t k * ‖g k‖ * ‖x k - x (k + 1)‖)
            = 2 * ‖x (k + 1) - x k‖ * (t k * ‖g k‖) := by
                rw [hnorm_rev]
                ring
        _ ≤ σ * ‖x (k + 1) - x k‖ ^ (2 : ℕ) + σ⁻¹ * (t k * ‖g k‖) ^ (2 : ℕ) := hyoung_aux
        _ =
            2 * ((σ / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) +
              (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ)) := by
                field_simp [pow_two, hω.sigma_pos.ne']
    nlinarith
  linarith

/- Helper for Lemma 9.13: the textbook three-point Bregman drop is exactly the negative
gradient-gap pairing from the add-form three-point identity. -/
lemma source0_mirrorDescentStepVariationalIneq
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    inner ℝ
        ((∇ (fun z ↦ (ω z).toReal) (x k)) - (∇ (fun z ↦ (ω z).toReal) (x (k + 1))))
        (u - x (k + 1)) ≤
      t k * inner ℝ (g k) (u - x (k + 1)) := by
  let a := x (k + 1)
  have ha : a ∈ C := h_traj.mem_feasible_set (k + 1)
  have haω : a ∈ subdifferential_domain ω := by
    simpa [a] using source0_mirrorDescent_memSubdifferentialDomain hω h_traj (k + 1)
  let v : E := t k • g k - ∇ (fun z ↦ (ω z).toReal) (x k)
  have hlinear : HasFDerivAt (fun z : E ↦ inner ℝ v z)
      (InnerProductSpace.toDual ℝ E v) a :=
    (InnerProductSpace.toDual ℝ E v).hasFDerivAt
  have hpotential : HasFDerivAt (fun z ↦ (ω z).toReal)
      (InnerProductSpace.toDual ℝ E (∇ (fun z ↦ (ω z).toReal) a)) a :=
    (hω_diff a haω).hasGradientAt.hasFDerivAt
  have hupdate : HasFDerivWithinAt
      (mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k))
      (InnerProductSpace.toDual ℝ E
        (v + ∇ (fun z ↦ (ω z).toReal) a)) C a := by
    have hadd := (hlinear.add hpotential).hasFDerivWithinAt (s := C)
    simpa [mirror_descent_update_objective_apply, v, map_add] using! hadd
  have hnonneg :
      0 ≤ inner ℝ (v + ∇ (fun z ↦ (ω z).toReal) a) (u - a) :=
    mirrorDescentGradientNonnegOfIsMinOn
      (C := C) h_problem.feasible_convex ha hu (h_traj.isMinOn k) hupdate
  dsimp [v, a] at hnonneg ⊢
  rw [inner_add_left, inner_sub_left, real_inner_smul_left] at hnonneg
  rw [inner_sub_left]
  linarith

/- Helper for Lemma 9.13: the exact forward three-point comparison is the only remaining gap
after the strong-convexity reduction. -/
lemma source0_mirrorDescent_stepPairingNext_le_threePointDifference
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    t k * inner ℝ (g k) (x (k + 1) - u) ≤
      B[ω] u (x k) - B[ω] u (x (k + 1)) - B[ω] (x (k + 1)) (x k) := by
  have hvariational :
      inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x k)) - (∇ (fun z ↦ (ω z).toReal) (x (k + 1))))
          (u - x (k + 1)) ≤
        t k * inner ℝ (g k) (u - x (k + 1)) :=
    source0_mirrorDescentStepVariationalIneq
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (σ := σ) (x := x) (g := g) (t := t) h_problem hω hω_diff h_traj k hu
  have hsplit :
      t k * inner ℝ (g k) (x (k + 1) - u) =
        -(t k * inner ℝ (g k) (u - x (k + 1))) := by
    -- Rewrite the forward displacement by reversing the comparison vector.
    rw [show x (k + 1) - u = -(u - x (k + 1)) by abel, inner_neg_right]
    ring
  -- Route correction: use the exact step variational inequality, then rewrite the target drop
  -- with the three-point identity instead of weakening it to a quadratic bound.
  rw [hsplit, mirrorDescent_targetDrop_eq_neg_threePointPairing]
  nlinarith

lemma source0_mirrorDescent_stepPairing_le_bregmanDrop
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    t k * inner ℝ (g k) (x k - u) ≤
      B[ω] u (x k) - B[ω] u (x (k + 1)) +
        (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) := by
  let _ := h_problem
  have hforward :
      t k * inner ℝ (g k) (x (k + 1) - u) ≤
        B[ω] u (x k) - B[ω] u (x (k + 1)) - B[ω] (x (k + 1)) (x k) :=
    source0_mirrorDescent_stepPairingNext_le_threePointDifference
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (σ := σ) (x := x) (g := g) (t := t) h_problem hω hω_diff h_traj k hu
  have hdisplacement :
      t k * inner ℝ (g k) (x k - x (k + 1)) ≤
        B[ω] (x (k + 1)) (x k) +
          (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) :=
    source0_mirrorDescent_stepDisplacement_le_bregmanCorrection
      (f := f) (ω := ω) (C := C) (σ := σ) (x := x) (g := g) (t := t)
      hω hω_diff h_traj k
  have hsplit :
      t k * inner ℝ (g k) (x k - u) =
        t k * inner ℝ (g k) (x (k + 1) - u) +
          t k * inner ℝ (g k) (x k - x (k + 1)) := by
    -- Split the step pairing into the forward comparison term and the displacement term.
    have hdecomp : x k - u = (x (k + 1) - u) + (x k - x (k + 1)) := by
      abel
    rw [hdecomp, inner_add_right]
    ring
  -- The exact forward three-point drop and the displacement correction now assemble directly.
  rw [hsplit]
  linarith

/- Helper for Lemma 9.13: the chosen mirror-descent subgradient controls the optimality gap by
the usual subgradient inequality at the current iterate. -/
lemma source0_mirrorDescent_subgradientGap_le_pairing
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    (f (x k)).toReal - fOpt ≤ inner ℝ (g k) (x k - xStar) := by
  have hsub :=
    h_traj.subgradient_mem k
  rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
    mem_subdifferential, is_subgradient_at_coe_iff] at hsub
  have hpointwise :
      (f xStar).toReal ≥ (f (x k)).toReal + inner ℝ (g k) (xStar - x k) :=
    hsub xStar
  have hreverse :
      inner ℝ (g k) (xStar - x k) = -inner ℝ (g k) (x k - xStar) := by
    rw [show xStar - x k = -(x k - xStar) by abel, inner_neg_right]
  -- Substitute the optimal-point value and reorient the displacement toward `xStar`.
  rw [optimal_point_toReal_eq_fOpt h_problem hxStar] at hpointwise
  nlinarith [hpointwise, hreverse]

/- Lemma 9.13: under the standing constrained-problem assumptions of Definition 9.1 and the
Bregman-potential assumptions of Definition 9.2, every step of a mirror-descent trajectory
satisfies the fundamental inequality
`t_k (f(x^k).toReal - f_opt) ≤ B_ω(xStar, x^k) - B_ω(xStar, x^(k+1)) + t_k^2 ‖g_k‖^2 / (2σ)` for
each optimal point `xStar ∈ XStar`. -/
theorem source0_mirror_descent_fundamental_inequality
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    t k * ((f (x k)).toReal - fOpt) ≤
      B[ω] xStar (x k) - B[ω] xStar (x (k + 1)) +
        (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) := by
  have hxStar_data : xStar ∈ C ∧ IsMinOn f C xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hgap :
      (f (x k)).toReal - fOpt ≤ inner ℝ (g k) (x k - xStar) :=
    source0_mirrorDescent_subgradientGap_le_pairing
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (x := x) (g := g) (t := t) h_problem h_traj hxStar k
  have hstep :
      t k * inner ℝ (g k) (x k - xStar) ≤
        B[ω] xStar (x k) - B[ω] xStar (x (k + 1)) +
          (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) :=
    source0_mirrorDescent_stepPairing_le_bregmanDrop
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (σ := σ) (x := x) (g := g) (t := t) h_problem hω hω_diff h_traj k hxStar_data.1
  -- Multiply the subgradient-gap inequality by the positive stepsize and then plug it into the
  -- generic one-step comparison inequality.
  nlinarith [h_traj.stepsize_pos k, hgap, hstep]

end
