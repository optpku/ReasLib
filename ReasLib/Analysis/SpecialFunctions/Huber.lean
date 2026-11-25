module

public import Mathlib.Analysis.Normed.Group.Basic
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
