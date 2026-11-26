module

public import Mathlib.Analysis.Normed.Group.Basic
public import ReasLib.Analysis.Calculus.FDeriv.Norm
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Analysis.InnerProductSpace.ClosedBall
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

universe u

noncomputable section

section

variable {E : Type u} [Norm E]

/-- The radial Huber penalty for a real threshold `ε` equals `‖x‖ ^ 2 / (2 * ε)`
when `‖x‖ ≤ ε` and `‖x‖ - ε / 2` when `ε < ‖x‖`. -/
def huberRadial (ε : ℝ) : E → ℝ :=
  fun x ↦ if ‖x‖ ≤ ε then ‖x‖ ^ 2 / (2 * ε) else ‖x‖ - ε / 2

/-- Evaluating the radial Huber penalty gives its defining piecewise formula. -/
theorem huberRadial_apply (ε : ℝ) (x : E) :
    huberRadial ε x =
      if ‖x‖ ≤ ε then ‖x‖ ^ 2 / (2 * ε) else ‖x‖ - ε / 2 :=
  rfl

/-- If `‖x‖ ≤ ε`, the radial Huber penalty equals the quadratic quotient
`‖x‖ ^ 2 / (2 * ε)`. -/
theorem huberRadial_of_norm_le (ε : ℝ) (x : E) (h : ‖x‖ ≤ ε) :
    huberRadial ε x = ‖x‖ ^ 2 / (2 * ε) := by
  simp [huberRadial_apply, h]

/-- If `ε < ‖x‖`, the radial Huber penalty equals the affine expression `‖x‖ - ε / 2`. -/
theorem huberRadial_of_lt_norm (ε : ℝ) (x : E) (h : ε < ‖x‖) :
    huberRadial ε x = ‖x‖ - ε / 2 := by
  simp [huberRadial_apply, not_le_of_gt h]

end

variable {E : Type u} [NormedAddCommGroup E]

/-- For a positive parameter `μ`, the Huber function equals `(1 / (2 * μ)) ‖x‖²` on the
closed ball `‖x‖ ≤ μ` and `‖x‖ - μ / 2` outside that ball. -/
def huber_function (μ : Set.Ioi (0 : ℝ)) : E → ℝ :=
  fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2

/-- Evaluating the Huber function gives its defining piecewise radial formula. -/
@[simp] theorem huber_function_apply (μ : Set.Ioi (0 : ℝ)) (x : E) :
    huber_function μ x =
      if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 :=
  rfl

/-- The Huber function is the function given by its piecewise radial formula. -/
@[simp] theorem huber_function_def (μ : Set.Ioi (0 : ℝ)) :
    (huber_function μ : E → ℝ) =
      fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 :=
  rfl

/-- On the closed ball `‖x‖ ≤ μ`, the Huber function agrees with its quadratic branch. -/
theorem huber_function_of_norm_le (μ : Set.Ioi (0 : ℝ)) {x : E} (hx : ‖x‖ ≤ μ) :
    huber_function μ x = (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) := by
  simp [huber_function, hx]

/-- Outside the closed ball `‖x‖ ≤ μ`, the Huber function equals `‖x‖ - μ / 2`. -/
theorem huber_function_of_mu_lt_norm (μ : Set.Ioi (0 : ℝ)) {x : E} (hx : μ < ‖x‖) :
    huber_function μ x = ‖x‖ - μ / 2 := by
  simp [huber_function, not_le_of_gt hx]

/-- At a positive threshold `μ`, the Huber function agrees pointwise with the
radial Huber penalty at the underlying real threshold. -/
theorem huber_function_eq_huberRadial (μ : Set.Ioi (0 : ℝ)) (x : E) :
    huber_function μ x = huberRadial (μ : ℝ) x := by
  rw [huber_function_apply, huberRadial_apply, one_div_mul_eq_div]

/-- The scalar Huber regularization term `ψ_μ(τ)` for a positive smoothing parameter `μ`,
defined as the supremum of `γ ↦ γ τ - (μ / 2) γ²` on the interval `[0, 1]`. -/
def huberOneSided (μ : {μ : ℝ // 0 < μ}) : ℝ → ℝ :=
  fun τ ↦
    sSup ((fun γ : ℝ ↦ γ * τ - ((μ : ℝ) / 2 : ℝ) * γ ^ (2 : ℕ)) '' Set.Icc (0 : ℝ) 1)

-- Proof sketch: unfold `huberOneSided`; the displayed supremum over `Set.Icc 0 1`
-- is exactly the defining scalar maximization problem.
/-- Evaluating the scalar Huber loss recovers the regularized maximization over `γ ∈ [0, 1]`. -/
theorem huberOneSided_apply
    (μ : {μ : ℝ // 0 < μ}) (τ : ℝ) :
    huberOneSided μ τ =
      sSup ((fun γ : ℝ ↦ γ * τ - (((μ : ℝ) / 2 : ℝ) * γ ^ (2 : ℕ))) '' Set.Icc (0 : ℝ) 1) :=
by
  -- This is the defining supremum formula.
  rfl

/-- The scalar quadratic maximand equals its unconstrained maximum minus a square term. -/
private theorem huberQuadratic_eq_completedSquare
    (μ : {μ : ℝ // 0 < μ}) (τ γ : ℝ) :
    γ * τ - (((μ : ℝ) / 2 : ℝ) * γ ^ (2 : ℕ)) =
      τ ^ (2 : ℕ) / (2 * (μ : ℝ)) -
        (((μ : ℝ) / 2 : ℝ) * (γ - τ / (μ : ℝ)) ^ (2 : ℕ)) := by
  have hμne : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
  field_simp [hμne]
  ring

-- Proof sketch: maximize the concave quadratic `γ ↦ γ τ - (μ / 2) γ²` on `[0, 1]`; the critical
-- point is `γ = τ / μ`, which for `τ ≥ 0` lies in `[0, 1]` exactly when `τ ≤ μ`, yielding the two branches.
/-- For `μ > 0` and `τ ≥ 0`, the scalar Huber loss is the usual quadratic-linear piecewise
function. -/
theorem huberOneSided_eq_piecewise
    (μ : {μ : ℝ // 0 < μ}) {τ : ℝ} (hτ : 0 ≤ τ) :
    huberOneSided μ τ =
      if τ ≤ (μ : ℝ) then τ ^ (2 : ℕ) / (2 * (μ : ℝ)) else τ - (μ : ℝ) / 2 := by
  let s : Set ℝ :=
    (fun γ : ℝ ↦ γ * τ - (((μ : ℝ) / 2 : ℝ) * γ ^ (2 : ℕ))) '' Set.Icc (0 : ℝ) 1
  have hs_nonempty : s.Nonempty := by
    -- The interval contains `0`, so the image set is nonempty.
    refine ⟨(fun γ : ℝ ↦ γ * τ - (((μ : ℝ) / 2 : ℝ) * γ ^ (2 : ℕ))) 0, ?_⟩
    exact ⟨0, by simp, rfl⟩
  rw [huberOneSided_apply]
  change sSup s = if τ ≤ (μ : ℝ) then τ ^ (2 : ℕ) / (2 * (μ : ℝ)) else τ - (μ : ℝ) / 2
  have hμhalf : 0 ≤ (μ : ℝ) / 2 := div_nonneg μ.2.le (by norm_num)
  by_cases hτμ : τ ≤ (μ : ℝ)
  · rw [if_pos hτμ]
    have hs_upper : ∀ y ∈ s, y ≤ τ ^ (2 : ℕ) / (2 * (μ : ℝ)) := by
      intro y hy
      rcases hy with ⟨γ, hγ, rfl⟩
      -- The completed-square form is maximized when the square term vanishes.
      calc
        (fun γ : ℝ ↦ γ * τ - (((μ : ℝ) / 2 : ℝ) * γ ^ (2 : ℕ))) γ
            = τ ^ (2 : ℕ) / (2 * (μ : ℝ)) -
                (((μ : ℝ) / 2 : ℝ) * (γ - τ / (μ : ℝ)) ^ (2 : ℕ)) := by
                  simpa using huberQuadratic_eq_completedSquare μ τ γ
        _ ≤ τ ^ (2 : ℕ) / (2 * (μ : ℝ)) := by
              exact sub_le_self _ (mul_nonneg hμhalf (sq_nonneg _))
    have hs_bdd : BddAbove s := ⟨τ ^ (2 : ℕ) / (2 * (μ : ℝ)), hs_upper⟩
    have hopt_mem :
        τ ^ (2 : ℕ) / (2 * (μ : ℝ)) ∈ s := by
      -- In the quadratic branch the critical point `γ = τ / μ` lies inside `[0, 1]`.
      refine ⟨τ / (μ : ℝ), ⟨div_nonneg hτ μ.2.le, ?_⟩, ?_⟩
      · exact (div_le_iff₀ μ.2).2 (by simpa using hτμ)
      · simpa using huberQuadratic_eq_completedSquare μ τ (τ / (μ : ℝ))
    refine le_antisymm ?_ ?_
    · exact csSup_le hs_nonempty hs_upper
    · exact le_csSup_of_le hs_bdd hopt_mem le_rfl
  · rw [if_neg hτμ]
    have hμ_le_τ : (μ : ℝ) ≤ τ := le_of_lt (lt_of_not_ge hτμ)
    have hs_upper : ∀ y ∈ s, y ≤ τ - (μ : ℝ) / 2 := by
      intro y hy
      rcases hy with ⟨γ, hγ, rfl⟩
      have hcritical_ge_one : 1 ≤ τ / (μ : ℝ) := by
        exact (one_le_div μ.2).2 hμ_le_τ
      have hsq_compare :
          (1 - τ / (μ : ℝ)) ^ (2 : ℕ) ≤ (γ - τ / (μ : ℝ)) ^ (2 : ℕ) := by
        let a : ℝ := τ / (μ : ℝ)
        have hleft_nonneg : 0 ≤ a - 1 := sub_nonneg.mpr hcritical_ge_one
        have hright_nonneg : 0 ≤ a - γ :=
          sub_nonneg.mpr (hγ.2.trans hcritical_ge_one)
        have hmono : a - 1 ≤ a - γ := sub_le_sub_left hγ.2 a
        have hsquare : (a - 1) ^ (2 : ℕ) ≤ (a - γ) ^ (2 : ℕ) := by
          exact (sq_le_sq₀ hleft_nonneg hright_nonneg).2 hmono
        have hleft : (1 - a) ^ (2 : ℕ) = (a - 1) ^ (2 : ℕ) := by
          ring
        have hright : (γ - a) ^ (2 : ℕ) = (a - γ) ^ (2 : ℕ) := by
          ring
        simpa [a, hleft, hright] using hsquare
      have hone_value :
          τ ^ (2 : ℕ) / (2 * (μ : ℝ)) -
              (((μ : ℝ) / 2 : ℝ) * (1 - τ / (μ : ℝ)) ^ (2 : ℕ)) =
            τ - (μ : ℝ) / 2 := by
        simpa using (huberQuadratic_eq_completedSquare μ τ 1).symm
      -- When `τ / μ ≥ 1`, the closest point of `[0, 1]` to the critical point is `γ = 1`.
      calc
        γ * τ - (((μ : ℝ) / 2 : ℝ) * γ ^ (2 : ℕ))
            = τ ^ (2 : ℕ) / (2 * (μ : ℝ)) -
                (((μ : ℝ) / 2 : ℝ) * (γ - τ / (μ : ℝ)) ^ (2 : ℕ)) := by
                  simpa using huberQuadratic_eq_completedSquare μ τ γ
        _ ≤ τ ^ (2 : ℕ) / (2 * (μ : ℝ)) -
              (((μ : ℝ) / 2 : ℝ) * (1 - τ / (μ : ℝ)) ^ (2 : ℕ)) := by
              exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsq_compare hμhalf) _
        _ = τ - (μ : ℝ) / 2 := hone_value
    have hs_bdd : BddAbove s := ⟨τ - (μ : ℝ) / 2, hs_upper⟩
    have hone_mem : τ - (μ : ℝ) / 2 ∈ s := by
      -- In the linear branch the endpoint `γ = 1` attains the supremum.
      refine ⟨1, by simp, ?_⟩
      ring
    refine le_antisymm ?_ ?_
    · exact csSup_le hs_nonempty hs_upper
    · exact le_csSup_of_le hs_bdd hone_mem le_rfl

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic branch of the Huber function has derivative
`y ↦ ⟪x / μ, y⟫`. -/
theorem hasFDerivAt_huber_quadratic_branch (μ : PosReal) (x : E) :
    HasFDerivAt (fun y : E ↦ (1 / (2 * μ : ℝ)) * ‖y‖ ^ (2 : ℕ))
      (InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • x))) x := by
  -- Differentiate `‖y‖²`, then rescale by the quadratic Huber coefficient.
  have hsq :
      HasFDerivAt (fun y : E ↦ ‖y‖ ^ (2 : ℕ)) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hscaled :
      HasFDerivAt (fun y : E ↦ (1 / (2 * μ : ℝ)) * ‖y‖ ^ (2 : ℕ))
        ((1 / (2 * μ : ℝ)) • (2 • innerSL ℝ x)) x :=
    hsq.const_mul (1 / (2 * μ : ℝ))
  have hfrechet :
      ((1 / (2 * μ : ℝ)) • (2 • innerSL ℝ x)) =
        InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • x)) := by
    ext y
    simp
    field_simp [show (μ : ℝ) ≠ 0 by exact ne_of_gt μ.2]
  rw [hfrechet] at hscaled
  simpa using hscaled

/-- On the boundary `‖x‖ = μ`, the Huber remainder is still controlled
by the same quadratic error with linear part `y ↦ ⟪x / μ, y⟫`. -/
theorem huber_boundary_remainder_bound (μ : PosReal) (x y : E) (hx : ‖x‖ = μ) :
    ‖huber_function μ y - huber_function μ x
        - (InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • x))) (y - x)‖ ≤
      (1 / (2 * μ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) := by
  have hx_ne : x ≠ 0 := by
    intro hzero
    simp [hzero] at hx
    exact (ne_of_gt μ.2) hx.symm
  by_cases hy : ‖y‖ ≤ μ
  · -- On the quadratic side, the remainder is exactly `(1 / (2 μ)) ‖y - x‖²`.
    have hx_le : ‖x‖ ≤ μ := le_of_eq hx
    rw [huber_function_of_norm_le μ hy, huber_function_of_norm_le μ hx_le]
    have hsquare :
        ‖y‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ (2 : ℕ) := by
      calc
        ‖y‖ ^ (2 : ℕ) = ‖x + (y - x)‖ ^ (2 : ℕ) := by
          congr 1
          abel_nf
        _ = ‖x‖ ^ (2 : ℕ) + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ (2 : ℕ) := by
          simpa using norm_add_sq_real x (y - x)
    have hinner :
        (InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • x))) (y - x) =
          (1 / μ : ℝ) * inner ℝ x (y - x) := by
      simp
    rw [Real.norm_eq_abs, hinner]
    have hformula :
        (1 / (2 * μ : ℝ)) * ‖y‖ ^ (2 : ℕ) - (1 / (2 * μ : ℝ)) * ‖x‖ ^ (2 : ℕ)
          - (1 / μ : ℝ) * inner ℝ x (y - x) =
            (1 / (2 * μ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) := by
      field_simp [show (μ : ℝ) ≠ 0 by exact ne_of_gt μ.2]
      nlinarith [hsquare]
    have hnonneg : 0 ≤ (1 / (2 * μ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) := by
      have hcoef : 0 ≤ (1 / (2 * μ : ℝ)) := by
        have htwo : (0 : ℝ) < 2 := by norm_num
        exact le_of_lt (one_div_pos.mpr (mul_pos htwo μ.2))
      exact mul_nonneg hcoef (sq_nonneg ‖y - x‖)
    rw [hformula, abs_of_nonneg hnonneg]
  · -- On the affine side, the boundary remainder is the norm remainder at the nonzero point `x`.
    have hy_lt : μ < ‖y‖ := lt_of_not_ge hy
    have hx_le : ‖x‖ ≤ μ := le_of_eq hx
    have hμ_quad : (1 / (2 * μ : ℝ)) * (μ : ℝ) ^ (2 : ℕ) = μ / 2 := by
      field_simp [show (μ : ℝ) ≠ 0 by exact ne_of_gt μ.2]
    have hinner :
        (InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • x))) (y - x) =
          (1 / μ : ℝ) * inner ℝ x (y - x) := by
      simp
    rw [huber_function_of_mu_lt_norm μ hy_lt, huber_function_of_norm_le μ hx_le, hx,
      Real.norm_eq_abs, hinner]
    have hbound := norm_linearization_bound x y hx_ne
    rw [hx, Real.norm_eq_abs, hinner] at hbound
    have hrewrite :
        |‖y‖ - μ / 2 - (1 / (2 * μ : ℝ)) * μ ^ (2 : ℕ) - (1 / μ : ℝ) * inner ℝ x (y - x)| =
          |‖y‖ - μ - (1 / μ : ℝ) * inner ℝ x (y - x)| := by
      have harith :
          ‖y‖ - μ / 2 - (1 / (2 * μ : ℝ)) * μ ^ (2 : ℕ) - (1 / μ : ℝ) * inner ℝ x (y - x) =
            ‖y‖ - μ - (1 / μ : ℝ) * inner ℝ x (y - x) := by
        rw [hμ_quad]
        ring_nf
      exact congrArg abs harith
    rw [hrewrite]
    exact hbound

/-- The Huber function has Fréchet derivative
`y ↦ ⟪radial_ball_clip μ x / μ, y⟫` at every point. -/
theorem hasFDerivAt_huber_function_radial_ball_clip (μ : PosReal) (x : E) :
    HasFDerivAt (huber_function μ : E → ℝ)
      (InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • radial_ball_clip μ x))) x := by
  by_cases hinside : ‖x‖ < μ
  · -- In the strict interior, the Huber function agrees locally with the quadratic branch.
    have hlocal :
        (huber_function μ : E → ℝ) =ᶠ[nhds x] fun y : E ↦ (1 / (2 * μ : ℝ)) * ‖y‖ ^ (2 : ℕ) := by
      let δ : ℝ := μ - ‖x‖
      have hδ : 0 < δ := by
        dsimp [δ]
        linarith
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      have hy_norm : ‖y‖ ≤ μ := by
        have hy_lt : ‖y - x‖ < δ := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, δ] using hy
        calc
          ‖y‖ = ‖x + (y - x)‖ := by
            congr 1
            abel_nf
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        linarith
      exact huber_function_of_norm_le μ hy_norm
    have hclip : radial_ball_clip μ x = x := by
      simp [radial_ball_clip, le_of_lt hinside]
    simpa [hclip] using
      (hasFDerivAt_huber_quadratic_branch (E := E) μ x).congr_of_eventuallyEq hlocal
  · by_cases houtside : μ < ‖x‖
    · -- Outside the ball, the Huber function agrees locally with the affine norm branch.
      have hx_ne : x ≠ 0 := by
        intro hzero
        have houtside_zero : μ < (0 : ℝ) := by
          simpa [hzero] using houtside
        exact (not_lt_of_ge (le_of_lt (μ.2 : 0 < (μ : ℝ)))) houtside_zero
      have hlocal :
          (huber_function μ : E → ℝ) =ᶠ[nhds x] fun y : E ↦ ‖y‖ - μ / 2 := by
        let δ : ℝ := (‖x‖ - μ) / 2
        have hδ : 0 < δ := by
          dsimp [δ]
          linarith
        filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
        have hy_lt : ‖y - x‖ < δ := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, δ] using hy
        have hy_norm : μ < ‖y‖ := by
          have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
            calc
              ‖x‖ = ‖y + (x - y)‖ := by
                congr 1
                abel_nf
              _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
              _ = ‖y‖ + ‖y - x‖ := by rw [norm_sub_rev]
          have hlower : ‖x‖ - ‖y - x‖ ≤ ‖y‖ := by
            linarith [htri]
          have hy_small : ‖y - x‖ < (‖x‖ - μ) / 2 := by
            simpa [δ] using hy_lt
          have hμ_lt : μ < ‖x‖ - ‖y - x‖ := by
            linarith [hy_small]
          linarith
        exact huber_function_of_mu_lt_norm μ hy_norm
      have hnorm :
          HasFDerivAt (fun y : E ↦ ‖y‖ - (μ : ℝ) / 2)
            (InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x))) x := by
        simpa using HasFDerivAt.sub_const (c := ((μ : ℝ) / 2))
          (InnerProductSpace.hasFDerivAt_norm_of_ne_zero x hx_ne)
      have hclip :
          InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • radial_ball_clip μ x)) =
            InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x)) := by
        rw [radial_ball_clip, if_neg (not_le_of_gt houtside), smul_smul]
        have hscalar : (1 / μ : ℝ) * ((μ : ℝ) / ‖x‖) = (1 / ‖x‖ : ℝ) := by
          field_simp [show (μ : ℝ) ≠ 0 by exact ne_of_gt μ.2, houtside.ne']
        rw [hscalar]
      rw [hclip]
      exact hnorm.congr_of_eventuallyEq hlocal
    · -- On the boundary, both branches share the same first-order term.
      have hboundary : ‖x‖ = μ := le_antisymm (le_of_not_gt houtside) (le_of_not_gt hinside)
      have hboundaryDeriv :
          HasFDerivAt (huber_function μ : E → ℝ)
            (InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • x))) x := by
        rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
        intro c hc
        let δ : ℝ := 2 * (μ : ℝ) * c
        have hδ : 0 < δ := by
          have hμ : 0 < (μ : ℝ) := μ.2
          dsimp [δ]
          nlinarith
        filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
        have hy_lt : ‖y - x‖ < δ := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, δ] using hy
        have hy_le : ‖y - x‖ ≤ 2 * (μ : ℝ) * c := by
          exact le_of_lt hy_lt
        have hbound := huber_boundary_remainder_bound (E := E) μ x y hboundary
        have hsmall :
            (1 / (2 * μ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) ≤ c * ‖y - x‖ := by
          have hpos : 0 < (2 : ℝ) * (μ : ℝ) := by
            have htwo : (0 : ℝ) < 2 := by norm_num
            exact mul_pos htwo μ.2
          have hdiv : ‖y - x‖ / (2 * (μ : ℝ)) ≤ c := by
            rw [div_le_iff₀ hpos]
            simpa [mul_comm, mul_left_comm, mul_assoc] using hy_le
          calc
            (1 / (2 * μ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) = (‖y - x‖ / (2 * (μ : ℝ))) * ‖y - x‖ := by
              ring
            _ ≤ c * ‖y - x‖ := by
              exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
        exact le_trans hbound hsmall
      have hclip : radial_ball_clip μ x = x := by
        simp [radial_ball_clip, hboundary.le]
      simpa [hclip] using hboundaryDeriv

/-- For a positive parameter `μ`, the Huber function `huber_function μ` is globally
`(1 / μ)`-smooth. -/
theorem huber_function_is_inv_mu_smooth (μ : PosReal) :
    is_l_smooth_on (huber_function μ : E → ℝ) Set.univ (Real.toNNReal ((1 : ℝ) / μ)) := by
  rw [is_l_smooth_on]
  refine ⟨?_, ?_⟩
  · intro x _
    -- The explicit Fréchet derivative gives differentiability at every point.
    exact (hasFDerivAt_huber_function_radial_ball_clip (E := E) μ x).differentiableAt
  · -- The derivative field is `(1 / μ)` times the clipped-ball projection field.
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x _ y _
    have hx :
        fderiv ℝ (huber_function μ : E → ℝ) x =
          InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • radial_ball_clip μ x)) :=
      (hasFDerivAt_huber_function_radial_ball_clip (E := E) μ x).fderiv
    have hy :
        fderiv ℝ (huber_function μ : E → ℝ) y =
          InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • radial_ball_clip μ y)) :=
      (hasFDerivAt_huber_function_radial_ball_clip (E := E) μ y).fderiv
    rw [hx, hy]
    calc
      ‖InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • radial_ball_clip μ x)) -
          InnerProductSpace.toDualMap ℝ E (((1 / μ : ℝ) • radial_ball_clip μ y))‖ =
          ‖((1 / μ : ℝ) • radial_ball_clip μ x) - ((1 / μ : ℝ) • radial_ball_clip μ y)‖ := by
            simpa using (InnerProductSpace.toDualMap ℝ E).norm_map
              ((((1 / μ : ℝ) • radial_ball_clip μ x) - ((1 / μ : ℝ) • radial_ball_clip μ y)))
      _ = ‖(1 / μ : ℝ) • (radial_ball_clip μ x - radial_ball_clip μ y)‖ := by
            rw [smul_sub]
      _ = |(1 / μ : ℝ)| * ‖radial_ball_clip μ x - radial_ball_clip μ y‖ := norm_smul _ _
      _ = (1 / μ : ℝ) * ‖radial_ball_clip μ x - radial_ball_clip μ y‖ := by
            have hμ_nonneg : 0 ≤ ((1 : ℝ) / (μ : ℝ)) := by
              exact le_of_lt (one_div_pos.mpr μ.2)
            rw [abs_of_nonneg hμ_nonneg]
      _ ≤ (1 / μ : ℝ) * ‖x - y‖ := by
            have hclip : ‖radial_ball_clip μ x - radial_ball_clip μ y‖ ≤ ‖x - y‖ := by
              simpa using (radial_ball_clip_nonexpansive (E := E) μ).norm_sub_le x y
            have hμ_nonneg : 0 ≤ ((1 : ℝ) / (μ : ℝ)) := by
              exact le_of_lt (one_div_pos.mpr μ.2)
            exact mul_le_mul_of_nonneg_left hclip hμ_nonneg
      _ = (Real.toNNReal ((1 : ℝ) / μ) : ℝ) * ‖x - y‖ := by
            rw [Real.coe_toNNReal ((1 : ℝ) / μ) (le_of_lt (one_div_pos.mpr μ.2))]

/-- The Fréchet derivative of the Huber function at `x` with positive threshold `μ` is
the Riesz functional associated to `(1 / μ) • (x - u)`, where the radial shrinkage point is
`u = (1 - μ / max ‖x‖ μ) • x`. -/
theorem hasFDerivAt_huber_function_inv_mu_smul_sub_shrinkage
    (μ : PosReal) (x : E) :
    HasFDerivAt (huber_function μ : E → ℝ)
      (InnerProductSpace.toDualMap ℝ E
        (((1 : ℝ) / μ) • (x - (1 - (μ : ℝ) / max ‖x‖ μ) • x))) x := by
  -- Rewrite the clipped vector field in terms of radial shrinkage.
  simpa [radial_ball_clip_eq_sub_shrinkage] using
    hasFDerivAt_huber_function_radial_ball_clip (E := E) μ x

/-- The Fréchet derivative of the Huber function is represented by the usual radial piecewise
vector field:
`(1 / μ) • x` on the ball `‖x‖ ≤ μ` and `(1 / ‖x‖) • x` outside it. -/
theorem hasFDerivAt_huber_function_piecewise (μ : PosReal) (x : E) :
    HasFDerivAt (huber_function μ : E → ℝ)
      (InnerProductSpace.toDualMap ℝ E
        (if ‖x‖ ≤ μ then ((1 : ℝ) / μ) • x else (1 / ‖x‖) • x)) x := by
  by_cases hx : ‖x‖ ≤ μ
  · -- Inside the ball, clipping is the identity.
    simpa [radial_ball_clip, hx] using
      hasFDerivAt_huber_function_radial_ball_clip (E := E) μ x
  · -- Outside the ball, clipping rescales `x` onto the sphere of radius `μ`.
    have hlt : μ < ‖x‖ := lt_of_not_ge hx
    have hscalar : (1 / μ : ℝ) * ((μ : ℝ) / ‖x‖) = (1 / ‖x‖ : ℝ) := by
      field_simp [show (μ : ℝ) ≠ 0 by exact ne_of_gt μ.2, hlt.ne']
    convert hasFDerivAt_huber_function_radial_ball_clip (E := E) μ x using 1
    ext z
    simp only [one_div, InnerProductSpace.toDualMap_apply_apply, map_smul,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, radial_ball_clip, hx, if_false,
      smul_smul]
    calc
      ‖x‖⁻¹ * inner ℝ x z = ((μ : ℝ)⁻¹ * ((μ : ℝ) / ‖x‖)) * inner ℝ x z := by
        congr 1
        simpa [one_div] using hscalar.symm

end
