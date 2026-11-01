import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_13
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_12
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_7
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_8
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_24
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_5
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_8
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap08.Algorithm_8_3
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap09.Definition_9_3
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap09.Theorem_9_16
import ReasLib.MergeRecovery.PrivateAccess

universe u

open InnerProductSpace (toDualMap)
open WithLp (toLp)

noncomputable section

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Δ" => (toLp 2 '' (stdSimplex ℝ (Fin n) : Set (Fin n → ℝ)) : Set E)
local notation "ω" => ((fun z : E ↦ ‖z‖ ^ (2 : ℕ) / 2) : E → ℝ)
local notation "ωₑ" => Function.toEReal ω

/- Text 9.8 is `source-facing`: the textbook specializes mirror descent on the simplex to the
Euclidean distance-generating function `ω(x) = ‖x‖₂² / 2`, initialized at the uniform point
`(1 / n) e`. The `core/canonical` owner for this rate statement is therefore the Chapter 9
trajectory predicate `is_mirror_descent_trajectory` together with the fixed-horizon rate theorem
`mirror_descent_best_value_gap_le_one_div_sqrt_of_constant_stepsizes`; the Euclidean
projected-subgradient formulation is only a `bridge/view`, supplied by Text 9.5. In the current
project the ambient Euclidean owner is `EuclideanSpace ℝ (Fin n)`, the simplex is the transported
set `toLp 2 '' stdSimplex ℝ (Fin n)`, and the uniform initial point is the transport of the
canonical simplex barycenter. -/

-- The coordinate-side owner is `stdSimplex.barycenter`; `uniform_simplex_point` is only its
-- Euclidean transported view in the image simplex `Δ`.
/- The canonical uniform initial point `x⁰ = (1 / n) e` in the Euclidean simplex
`toLp 2 '' stdSimplex ℝ (Fin n)`, obtained by transporting `stdSimplex.barycenter`, for
`n > 0`. -/
section Rate

variable {f : EuclideanSpace ℝ (Fin n) → EReal}
variable {XStar : Set (EuclideanSpace ℝ (Fin n))} {fOpt : ℝ}
variable (h_problem : IsConstrainedConvexProblem f Δ XStar fOpt)
variable
  (h_bound :
    SubgradientNormBoundOn f
      (toLp 2 '' (stdSimplex ℝ (Fin n) : Set (Fin n → ℝ)) :
        Set (EuclideanSpace ℝ (Fin n))))

-- Proof sketch: apply Theorem 9.16 to the Euclidean mirror map `ω(x) = ‖x‖² / 2` on the simplex
-- `Δ`, use `half_squared_norm_isBregmanPotentialOn_simplex` for the Bregman-potential owner, and
-- bound the initial Bregman term by `1` via
-- `half_squared_norm_bregman_le_one_of_mem_simplex` at the optimal point `xStar ∈ XStar ⊆ Δ`.
-- With `σ = 1`, `Θ₀ = 1`, and the constant stepsize
-- `t_k = √2 / (L_{f,2} √(N + 1))`, Theorem 9.16 reduces exactly to the displayed estimate.
/- Text 9.8: for mirror descent on the Euclidean simplex with mirror map
`ω(x) = ‖x‖₂² / 2`, uniform initialization `x⁰ = (1 / n)e`, and constant stepsizes
`t_k = √2 / (L_{f,2} √(N + 1))` on the first `N + 1` iterations, the running-best objective gap
is bounded by `√2 L_{f,2} / √(N + 1)`, with `L_{f,2}` represented here by `h_bound.L_f`. -/
theorem source0_euclidean_simplex_mirror_descent_best_value_gap_le
    (hn : 0 < n)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_problem : IsConstrainedConvexProblem f Δ XStar fOpt)
    (h_traj : source0_is_mirror_descent_trajectory (fun y ↦ (f y).toReal) ω Δ x g t)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ XStar)
    (hx0 : x 0 = (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)))
    {N : ℕ}
    (h_stepsize :
      ∀ k : Fin (N + 1),
        t k = Real.sqrt 2 / (h_bound.L_f * Real.sqrt (N + 1 : ℝ))) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      Real.sqrt 2 * h_bound.L_f / Real.sqrt (N + 1 : ℝ) := by
  have hω_diff : ∀ z ∈ subdifferential_domain ωₑ,
      DifferentiableAt ℝ (fun w ↦ (ωₑ w).toReal) z := by
    intro z hz
    simpa [Function.toEReal] using
      (hasGradientAt_half_squared_norm_div_two z).differentiableAt
  have h_bregman_upper : B[ωₑ] xStar (x 0) ≤ 1 := by
    rw [hx0]
    apply half_squared_norm_bregman_le_one_of_mem_simplex hn
    exact (by simpa [h_problem.optimal_set_eq] using hxStar : xStar ∈ Δ ∧ IsMinOn f Δ xStar).1
  have h_stepsize' :
      (fun k : Fin (N + 1) ↦ t k) =
        mirror_descent_textbook_stepsize 1 h_bound.L_f 1 N := by
    funext k
    simpa using h_stepsize k
  have h_rate :=
    source0_mirror_descent_best_value_gap_le_one_div_sqrt_of_constant_stepsizes
      h_problem (half_squared_norm_isBregmanPotentialOn_simplex (n := n)) hω_diff h_bound
      h_traj 1 hxStar h_bregman_upper h_stepsize'
  simpa [mul_comm] using h_rate

section Bridge

variable (hn : 0 < n)
variable
  (g : ℕ →
    (toLp 2 '' (stdSimplex ℝ (Fin n) : Set (Fin n → ℝ)) :
      Set (EuclideanSpace ℝ (Fin n))) →
    EuclideanSpace ℝ (Fin n))
  (t : ℕ → ℝ)

local notation "x[" k "]" =>
  projected_subgradient_method Δ h_problem.feasible_nonempty h_problem.feasible_closed
    h_problem.feasible_convex g t (uniform_simplex_point hn) k
local notation "x̄" =>
  projected_subgradient_method_iterate Δ h_problem.feasible_nonempty h_problem.feasible_closed
    h_problem.feasible_convex g t (uniform_simplex_point hn)
local notation "x̄[" k "]" => x̄ k

-- Proof sketch: feasibility of each iterate is automatic because `projected_subgradient_method`
-- is `Δ`-valued, the Euclidean subgradient hypothesis supplies the corresponding trajectory
-- clause, `h_stepsize_pos` supplies positivity, and Text 9.5
-- identifies the projected-subgradient minimization with the Euclidean mirror-descent one-step
-- minimization.
/- The projected-subgradient iterates on the Euclidean simplex, started at the uniform point,
form the specialized mirror-descent trajectory for `ω(x) = ‖x‖₂² / 2`. This is the explicit
Text 9.5 bridge between the Chapter 8 recursive iterates and the Chapter 9 owner
`is_mirror_descent_trajectory`. -/
theorem source0_projected_subgradient_method_is_mirror_descent_trajectory
    (hn : 0 < n)
    (h_problem : IsConstrainedConvexProblem f Δ XStar fOpt)
    (h_subgrad :
      ∀ k,
        g k
            (projected_subgradient_method Δ h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex g t
              (uniform_simplex_point (n := n) hn) k) ∈
          innerProductSubdifferentialAt (fun y ↦ (f y).toReal)
            (projected_subgradient_method_iterate Δ h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex g t
              (uniform_simplex_point (n := n) hn) k))
    (h_stepsize_pos : ∀ k, 0 < t k) :
    source0_is_mirror_descent_trajectory
      (fun y ↦ (f y).toReal)
      ω
      Δ
      (projected_subgradient_method_iterate Δ h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t
        (uniform_simplex_point (n := n) hn))
      (fun k ↦
        g k
          (projected_subgradient_method Δ h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t (uniform_simplex_point (n := n) hn) k))
      t := by
  unfold source0_is_mirror_descent_trajectory
  let x0 : Δ := uniform_simplex_point (n := n) hn
  let xSeq : ℕ → Δ :=
    projected_subgradient_method Δ h_problem.feasible_nonempty h_problem.feasible_closed
      h_problem.feasible_convex g t x0
  let xBar : ℕ → E :=
    projected_subgradient_method_iterate Δ h_problem.feasible_nonempty h_problem.feasible_closed
      h_problem.feasible_convex g t x0
  intro k
  have hxk_mem : xBar k ∈ Δ := by
    -- Every projected-subgradient iterate is simplex-valued by construction.
    simp [xBar, projected_subgradient_method_iterate]
  have hxkp1_mem : xBar (k + 1) ∈ Δ := by
    -- The next iterate is again simplex-valued for the same subtype reason.
    simp [xBar, projected_subgradient_method_iterate]
  have hgk_mem :
      g k (xSeq k) ∈ innerProductSubdifferentialAt (fun y ↦ (f y).toReal) (xBar k) := by
    simpa [xSeq, xBar] using h_subgrad k
  have hstep_eq :
      xBar (k + 1) =
        Pp[Δ, h_problem.feasible_nonempty, h_problem.feasible_closed, h_problem.feasible_convex]
          (xBar k - t k • g k (xSeq k)) := by
    -- The Chapter 8 recursive update is exactly the projection formula used by Text 9.5.
    simpa [xBar, xSeq, projected_subgradient_method_iterate, projectionPoint] using
      projected_subgradient_method_iterate_succ Δ h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0 k
  -- Text 9.5 turns the projection update into the Euclidean mirror-descent minimizer condition.
  exact
    ⟨⟨hxk_mem, mem_subdifferential_domain_halfSquaredNorm (xBar k)⟩, hgk_mem,
      h_stepsize_pos k,
      (mirror_descent_half_squared_norm_step_iff_eq_projection
        Δ h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex
        (xBar k) (g k (xSeq k)) (xBar (k + 1)) (t k) hxkp1_mem).2 hstep_eq⟩

end Bridge

end Rate

end
