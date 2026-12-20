/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic lifts and their support functions

The graph of the negative half squared norm over a set gives the regularized support
supremum when paired with a direction in the `L²` product.
-/

@[expose] public section

universe u

noncomputable section

namespace SupportFunction

section Lift

variable {E : Type u} [Norm E]

/-- The quadratic graph over `Q` consists of the points `(y, -‖y‖² / 2)` for `y ∈ Q`.
Its support function gives a quadratically regularized supremum. -/
def quadraticLift (Q : Set E) : Set (E × ℝ) :=
  (fun y : E ↦ (y, -(‖y‖ ^ 2) / 2)) '' Q

/-- Transport the quadratic graph over `Q` to the `L²` product so it can be paired with
directions using the product inner product. -/
abbrev quadraticLiftL2 (Q : Set E) : Set (WithLp 2 (E × ℝ)) :=
  WithLp.toLp 2 '' quadraticLift Q

end Lift

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function of the lifted set `quadraticLift Q` sends
`(g, γ)` to the supremum over `y ∈ Q` of `⟪g, y⟫ - (γ / 2) ‖y‖²`, viewed in `EReal`. -/
theorem support_function_quadraticLift_apply (Q : Set E) (g : E) (γ : ℝ) :
    support_function_primal (quadraticLiftL2 Q) (WithLp.toLp 2 (g, γ)) =
      sSup
        ((fun y : E ↦ (((inner ℝ g y) - (γ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) '' Q) := by
  rw [support_function_eq_sSup, quadraticLiftL2, quadraticLift, Set.image_image, Set.image_image]
  congr 2
  funext y
  rw [WithLp.prod_inner_apply]
  change ((inner ℝ g y + (-(‖y‖ ^ 2) / 2) * γ : ℝ) : EReal) = _
  congr 1
  ring

/-- For `γ > 0`, the quadratic slice is obtained by completing the
square around the maximizer `γ⁻¹ • g`. -/
private lemma quadratic_slice_complete_square (g y : E) {γ : ℝ} (hγ : 0 < γ) :
    inner ℝ g y - (γ / 2) * ‖y‖ ^ 2 =
      ‖g‖ ^ 2 / (2 * γ) - (γ / 2) * ‖y - γ⁻¹ • g‖ ^ 2 := by
  -- Expand the norm square and collect the linear and quadratic terms in `y`.
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  rw [norm_sub_sq_real]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ)]
  rw [real_inner_smul_right, real_inner_comm y g]
  field_simp [hγ0]
  ring

/-- For `γ > 0`, the whole-space lifted support function at `(g, γ)` equals
`‖g‖² / (2γ)`, attained by the slice at `γ⁻¹ • g`. -/
-- Proof sketch: maximize the concave quadratic at `y = g / γ`.
theorem support_function_quadraticLift_univ_of_pos (g : E) {γ : ℝ} (hγ : 0 < γ) :
    support_function_primal (quadraticLiftL2 (Set.univ : Set E)) (WithLp.toLp 2 (g, γ)) =
      ((((‖g‖ ^ 2) / (2 * γ) : ℝ) : EReal)) := by
  -- Rewrite the whole-space support value as one `sSup` over the scalar quadratic slices.
  rw [support_function_quadraticLift_apply]
  let S : Set EReal :=
    (fun y : E ↦ (((inner ℝ g y) - (γ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) '' (Set.univ : Set E)
  change sSup S = ((((‖g‖ ^ 2) / (2 * γ) : ℝ) : EReal))
  refine sSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_
  · rintro _ ⟨y, -, rfl⟩
    -- The completed-square form shows every slice lies below the peak value.
    simp only
    rw [quadratic_slice_complete_square g y hγ]
    have hnonneg : 0 ≤ (γ / 2) * ‖y - γ⁻¹ • g‖ ^ 2 := by
      positivity
    exact_mod_cast sub_le_self _ hnonneg
  · intro w hw
    -- The candidate `y = γ⁻¹ • g` kills the square term and attains the upper bound.
    refine ⟨((‖g‖ ^ 2) / (2 * γ) : ℝ), ?_, ?_⟩
    · refine ⟨γ⁻¹ • g, Set.mem_univ _, ?_⟩
      simp only
      rw [quadratic_slice_complete_square g (γ⁻¹ • g) hγ]
      simp
    · simpa using hw

/-- The whole-space lifted support function takes the value `0` at `(0, 0)`. -/
-- Proof sketch: every term in the defining supremum is `0`.
theorem support_function_quadraticLift_univ_zero :
    support_function_primal (quadraticLiftL2 (Set.univ : Set E)) (WithLp.toLp 2 ((0 : E), (0 : ℝ))) =
      (0 : EReal) := by
  -- At `(0, 0)`, every slice value is exactly `0`, so the supremum is `0`.
  rw [support_function_quadraticLift_apply]
  simp

/-- On a nontrivial space, for `γ < 0`, every real threshold is exceeded by some quadratic
slice, so the whole-space supremum is unbounded above. -/
private lemma quadratic_slice_ge_of_neg [Nontrivial E]
    (g : E) {γ : ℝ} (hγ : γ < 0) (R : ℝ) :
    ∃ y : E, R ≤ inner ℝ g y - (γ / 2) * ‖y‖ ^ 2 := by
  -- Pick any nonzero ray and make the positive quadratic growth dominate the linear term.
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let a : ℝ := -(γ / 2) * ‖u‖ ^ 2
  have ha : 0 < a := by
    have hneg : 0 < -(γ / 2) := by
      linarith
    have hu_sq : 0 < ‖u‖ ^ 2 := by
      have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      nlinarith
    exact mul_pos hneg hu_sq
  let c : ℝ := inner ℝ g u
  let t : ℝ := max 1 ((|c| + |R| + 1) / a)
  refine ⟨t • u, ?_⟩
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht : 0 ≤ t := by
    linarith
  have hbound : |c| + |R| + 1 ≤ a * t := by
    have hquot : (|c| + |R| + 1) / a ≤ t := le_max_right _ _
    simpa [mul_comm] using (div_le_iff₀ ha).mp hquot
  have hc : -|c| ≤ c := neg_abs_le c
  have hstep1 : t * (-|c|) ≤ t * c := by
    exact mul_le_mul_of_nonneg_left hc ht
  have hstep2 : |R| + 1 ≤ a * t - |c| := by
    nlinarith
  have hnonneg : 0 ≤ a * t - |c| := by
    have : 0 ≤ |R| + 1 := by
      positivity
    linarith
  have hstep3 : a * t - |c| ≤ t * (a * t - |c|) := by
    nlinarith
  have hstep4 : t * (a * t - |c|) ≤ t * c + a * t ^ 2 := by
    nlinarith
  have hR : R ≤ |R| + 1 := by
    have hRabs : R ≤ |R| := le_abs_self R
    linarith
  have hexpr : inner ℝ g (t • u) - (γ / 2) * ‖t • u‖ ^ 2 = t * c + a * t ^ 2 := by
    simp [c, a, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    ring
  linarith [hR, hstep1, hstep2, hstep3, hstep4, hexpr]

/-- On a nontrivial real inner-product space, the negative-parameter branch of the whole-space
lifted support function is unbounded above. -/
-- Proof sketch: choose any nonzero vector and scale it to infinity, so the quadratic term
-- dominates with positive sign.
theorem support_function_quadraticLift_univ_of_neg [Nontrivial E]
    (g : E) {γ : ℝ} (hγ : γ < 0) :
    support_function_primal (quadraticLiftL2 (Set.univ : Set E)) (WithLp.toLp 2 (g, γ)) =
      ⊤ := by
  rw [support_function_quadraticLift_apply, EReal.eq_top_iff_forall_lt]
  intro R
  obtain ⟨y, hy⟩ := quadratic_slice_ge_of_neg g hγ (R + 1)
  have hlt : R < inner ℝ g y - (γ / 2) * ‖y‖ ^ 2 := lt_of_lt_of_le (by linarith) hy
  exact (EReal.coe_lt_coe_iff.mpr hlt).trans_le (le_sSup ⟨y, Set.mem_univ _, rfl⟩)

/-- If `g ≠ 0`, then the linear slice `y ↦ ⟪g, y⟫` exceeds every real
threshold along the ray generated by `g`. -/
private lemma inner_ge_of_ne_zero {g : E} (hg : g ≠ 0) (R : ℝ) :
    ∃ y : E, R ≤ inner ℝ g y := by
  -- Scale `g` so that the value becomes `R + |R| + 1`, which is strictly above `R`.
  have hg_sq : 0 < ‖g‖ ^ 2 := by
    have hg_norm : 0 < ‖g‖ := norm_pos_iff.mpr hg
    nlinarith
  let t : ℝ := (R + |R| + 1) / (‖g‖ ^ 2)
  refine ⟨t • g, ?_⟩
  have ht_eval : inner ℝ g (t • g) = R + |R| + 1 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [t]
    field_simp [ne_of_gt hg_sq]
  have hR : R ≤ R + |R| + 1 := by
    have hRabs : 0 ≤ |R| := abs_nonneg R
    linarith
  linarith [ht_eval, hR]

/-- For a nonzero vector `g`, the zero-parameter branch of the whole-space lifted support
function is unbounded above. -/
-- Proof sketch: with `γ = 0`, the defining supremum is the support function of the whole space,
-- which is unbounded above when `g ≠ 0`.
theorem support_function_quadraticLift_univ_zero_of_ne_zero {g : E} (hg : g ≠ 0) :
    support_function_primal (quadraticLiftL2 (Set.univ : Set E)) (WithLp.toLp 2 (g, 0)) =
      ⊤ := by
  rw [support_function_quadraticLift_apply, EReal.eq_top_iff_forall_lt]
  simp only [zero_div, zero_mul, sub_zero]
  intro R
  obtain ⟨y, hy⟩ := inner_ge_of_ne_zero hg (R + 1)
  have hlt : R < inner ℝ g y := lt_of_lt_of_le (by linarith) hy
  exact (EReal.coe_lt_coe_iff.mpr hlt).trans_le (le_sSup ⟨y, Set.mem_univ _, rfl⟩)

/-- On a nontrivial real inner-product space, the finite-value domain of the whole-space
lifted support function is exactly `(E × {γ > 0}) ∪ {(0, 0)}` in the raw `(g, γ)` coordinates. -/
-- Proof sketch: use the four whole-space value formulas above; under nontriviality the
-- only infinite values are `⊤`.
theorem finite_domain_quadraticLift_univ [Nontrivial E] :
    WithLp.toLp 2 ⁻¹' (finite_domain (support_function_primal (quadraticLiftL2 (Set.univ : Set E)))) =
      {p : E × ℝ | 0 < p.2 ∨ (p.1 = 0 ∧ p.2 = 0)} := by
  -- Split the raw coordinates by the sign of `γ` and invoke the branch formulas above.
  ext p
  rcases p with ⟨g, γ⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_finite_domain_iff]
  constructor
  · intro hp
    rcases hp with ⟨hp_top, _⟩
    by_cases hγpos : 0 < γ
    · exact Or.inl hγpos
    · have hγle : γ ≤ 0 := le_of_not_gt hγpos
      by_cases hγzero : γ = 0
      · subst γ
        right
        constructor
        · by_contra hg
          exact hp_top (support_function_quadraticLift_univ_zero_of_ne_zero hg)
        · rfl
      · have hγneg : γ < 0 := lt_of_le_of_ne hγle hγzero
        exact False.elim (hp_top (support_function_quadraticLift_univ_of_neg g hγneg))
  · intro hp
    rcases hp with hγpos | ⟨hg0, hγ0⟩
    · constructor
      · rw [support_function_quadraticLift_univ_of_pos g hγpos]
        exact EReal.coe_ne_top _
      · rw [support_function_quadraticLift_univ_of_pos g hγpos]
        exact EReal.coe_ne_bot _
    · subst hg0
      subst hγ0
      constructor
      · rw [support_function_quadraticLift_univ_zero]
        norm_num
      · rw [support_function_quadraticLift_univ_zero]
        norm_num

/-- On a nontrivial real inner-product space, the whole-space lifted support function lies in
its finite-value domain at `(g, γ)` exactly when `γ > 0` or `(g, γ) = (0, 0)`. -/
theorem mem_finite_domain_quadraticLift_univ_iff [Nontrivial E] (g : E) (γ : ℝ) :
    WithLp.toLp 2 (g, γ) ∈ finite_domain (support_function_primal (quadraticLiftL2 (Set.univ : Set E))) ↔
      0 < γ ∨ (g = 0 ∧ γ = 0) := by
  -- This is the pointwise restatement of the raw-coordinate domain equality.
  change (g, γ) ∈ WithLp.toLp 2 ⁻¹' (finite_domain (support_function_primal (quadraticLiftL2 (Set.univ : Set E)))) ↔
    0 < γ ∨ (g = 0 ∧ γ = 0)
  rw [finite_domain_quadraticLift_univ]
  rfl

end SupportFunction

end
