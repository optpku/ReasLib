/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration
public import ReasLib.Optimization.Proximal.MoreauEnvelope
import Mathlib.Tactic.Module

/-!
# Dependence of the proximal-gradient residual on curvature

At a fixed point in the interior of the smooth term's effective domain, the
proximal-gradient displacement is the gradient mapping scaled by the reciprocal
of the curvature parameter. A proximal support inequality gives a quadratic
comparison between the mapping norms at two positive curvatures.

The norm is nondecreasing in the curvature, while its quotient by the curvature
is nonincreasing. The module also compares weighted squared residuals under
curvature bounds and gives a difference identity for the forward-gradient inputs
at two points.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} [IsProperExtendedRealFunction g]
  [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]

/-- The proximal-gradient update equals the current point minus the stepsize-scaled gradient mapping. -/
lemma prox_grad_operator_eq_sub_gradient_mapping
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : PosReal)
    (x : interior (effective_domain f)) :
    T[L, f, g] x = (x : E) - (1 / (L : ℝ)) • G[L, f, g] x := by
  have hL : (1 / (L : ℝ)) * (L : ℝ) = 1 := by
    field_simp [show (L : ℝ) ≠ 0 by exact L.2.ne']
  -- Solve the defining identity `G_L(x) = L • (x - T_L(x))` for `T_L(x)`.
  calc
    T[L, f, g] x = (x : E) - ((x : E) - T[L, f, g] x) := by
      exact (sub_sub_cancel (x : E) (T[L, f, g] x)).symm
    _ = (x : E) - (1 / (L : ℝ)) • G[L, f, g] x := by
      rw [gradient_mapping_apply, smul_smul, hL, one_smul]

/-- The gradient mapping satisfies the real-valued proximal support inequality at the proximal-gradient point. -/
lemma gradient_mapping_support_ineq_real
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : PosReal)
    (x : interior (effective_domain f)) :
    T[L, f, g] x ∈ effective_domain g ∧
      ∀ y ∈ effective_domain g,
        inner ℝ
            (G[L, f, g] x - ∇ (fun z ↦ (f z).toReal) (x : E))
            (y - T[L, f, g] x) ≤
          (g y).toReal - (g (T[L, f, g] x)).toReal := by
  let z : E := (x : E) - (1 / (L : ℝ)) • ∇ (fun y ↦ (f y).toReal) (x : E)
  let hg_convex : is_convex_function g := Fact.out
  have hprox :
      prox[((((1 / L : PosReal) : EReal) • g))] z = {T[L, f, g] x} := by
    -- Unfold the Chapter 10 prox-gradient operator back to the singleton proximal point.
    simpa [z, proximal_gradient_step] using prox_grad_operator_eq_singleton f g L x
  rcases scaled_prox_singleton_support_of_proper_convex
      g
      (1 / L)
      inferInstance
      hg_convex
      z
      (T[L, f, g] x)
      hprox with
    ⟨hTx_eff, hsupport⟩
  refine ⟨hTx_eff, ?_⟩
  intro y hy
  have hy_val :
      g y = (((g y).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hy).ne
        (‹IsProperExtendedRealFunction g›.ne_bot y)).symm
  have hTx_val :
      g (T[L, f, g] x) = ((((g (T[L, f, g] x)).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hTx_eff).ne
        (‹IsProperExtendedRealFunction g›.ne_bot _)).symm
  have hz :
      z - T[L, f, g] x =
        (1 / (L : ℝ)) •
          (G[L, f, g] x - ∇ (fun y ↦ (f y).toReal) (x : E)) := by
    -- Rewrite the forward point using `T_L(x) = x - (1 / L) G_L(x)`.
    calc
      z - T[L, f, g] x =
          ((x : E) - (1 / (L : ℝ)) • ∇ (fun y ↦ (f y).toReal) (x : E)) -
            ((x : E) - (1 / (L : ℝ)) • G[L, f, g] x) := by
              rw [prox_grad_operator_eq_sub_gradient_mapping]
      _ = (1 / (L : ℝ)) • G[L, f, g] x -
            (1 / (L : ℝ)) • ∇ (fun y ↦ (f y).toReal) (x : E) := by
              abel
      _ = (1 / (L : ℝ)) •
            (G[L, f, g] x - ∇ (fun y ↦ (f y).toReal) (x : E)) := by
              rw [smul_sub]
  have hLinv : (1 / (1 / L : PosReal) : ℝ) = (L : ℝ) := by
    simp [one_div]
  have hvector :
      ((1 / (1 / L : PosReal) : ℝ) • (z - T[L, f, g] x)) =
        G[L, f, g] x - ∇ (fun y ↦ (f y).toReal) (x : E) := by
    have hcancel : (L : ℝ) * (1 / (L : ℝ)) = 1 := by
      field_simp [show (L : ℝ) ≠ 0 by exact L.2.ne']
    -- The scaling coming from Chapter 6 cancels the stepsize `1 / L`.
    rw [hz, hLinv, smul_smul, hcancel, one_smul]
  have hsupportE := hsupport y hy
  rw [hvector, hy_val, hTx_val] at hsupportE
  have hsupportE' :
      (((inner ℝ
          (G[L, f, g] x - ∇ (fun z ↦ (f z).toReal) (x : E))
          (y - T[L, f, g] x) : ℝ)) : EReal) ≤
        (((((g y).toReal - (g (T[L, f, g] x)).toReal : ℝ)) : EReal)) := by
    simpa [EReal.coe_sub] using hsupportE
  -- Convert the extended-real inequality back to the real line once both values are finite.
  exact EReal.coe_le_coe_iff.mp hsupportE'

/-- Two positive stepsizes satisfy a quadratic bound relating their gradient-mapping norms. -/
lemma gradient_mapping_quadratic_bound
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L₁ L₂ : PosReal)
    (x : interior (effective_domain f)) :
    (1 / (L₁ : ℝ)) * ‖G[L₁, f, g] x‖ ^ (2 : ℕ) +
        (1 / (L₂ : ℝ)) * ‖G[L₂, f, g] x‖ ^ (2 : ℕ) ≤
      ((1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ))) *
        ‖G[L₁, f, g] x‖ * ‖G[L₂, f, g] x‖ := by
  let grad := ∇ (fun z ↦ (f z).toReal) (x : E)
  let G₁ := G[L₁, f, g] x
  let G₂ := G[L₂, f, g] x
  let T₁ := T[L₁, f, g] x
  let T₂ := T[L₂, f, g] x
  rcases gradient_mapping_support_ineq_real f g L₁ x with
    ⟨hT₁_eff, hsupport₁⟩
  rcases gradient_mapping_support_ineq_real f g L₂ x with
    ⟨hT₂_eff, hsupport₂⟩
  have h₁ :
      inner ℝ (G₁ - grad) (T₂ - T₁) ≤
        (g T₂).toReal - (g T₁).toReal := by
    simpa [G₁, T₁, T₂, grad] using hsupport₁ T₂ hT₂_eff
  have h₂ :
      inner ℝ (G₂ - grad) (T₁ - T₂) ≤
        (g T₁).toReal - (g T₂).toReal := by
    simpa [G₂, T₁, T₂, grad] using hsupport₂ T₁ hT₁_eff
  have hsum :
      0 ≤ inner ℝ (G₁ - G₂) (T₁ - T₂) := by
    have hsum0 :
        inner ℝ (G₁ - grad) (T₂ - T₁) +
            inner ℝ (G₂ - grad) (T₁ - T₂) ≤
          0 := by
      linarith
    have hleft :
        inner ℝ (G₁ - grad) (T₂ - T₁) +
            inner ℝ (G₂ - grad) (T₁ - T₂) =
          -inner ℝ (G₁ - G₂) (T₁ - T₂) := by
      -- The gradient terms cancel after adding the two support inequalities.
      have hneg : T₂ - T₁ = -(T₁ - T₂) := by
        abel
      have hsub : (G₂ - grad) - (G₁ - grad) = -(G₁ - G₂) := by
        abel
      calc
        inner ℝ (G₁ - grad) (T₂ - T₁) + inner ℝ (G₂ - grad) (T₁ - T₂) =
            -inner ℝ (G₁ - grad) (T₁ - T₂) + inner ℝ (G₂ - grad) (T₁ - T₂) := by
              rw [hneg, inner_neg_right]
        _ = inner ℝ (G₂ - grad) (T₁ - T₂) -
              inner ℝ (G₁ - grad) (T₁ - T₂) := by
              ring
        _ = inner ℝ ((G₂ - grad) - (G₁ - grad)) (T₁ - T₂) := by
              rw [← inner_sub_left]
        _ = -inner ℝ (G₁ - G₂) (T₁ - T₂) := by
              rw [hsub, inner_neg_left]
    rw [hleft] at hsum0
    linarith
  have hstep :
      T₁ - T₂ = (1 / (L₂ : ℝ)) • G₂ - (1 / (L₁ : ℝ)) • G₁ := by
    -- Rewrite the prox points using `T_L(x) = x - (1 / L) G_L(x)`.
    dsimp [T₁, T₂]
    rw [prox_grad_operator_eq_sub_gradient_mapping, prox_grad_operator_eq_sub_gradient_mapping]
    abel
  have hinner :
      inner ℝ (G₁ - G₂) ((1 / (L₂ : ℝ)) • G₂ - (1 / (L₁ : ℝ)) • G₁) =
        ((1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ))) * inner ℝ G₁ G₂ -
          (1 / (L₁ : ℝ)) * ‖G₁‖ ^ (2 : ℕ) -
          (1 / (L₂ : ℝ)) * ‖G₂‖ ^ (2 : ℕ) := by
    -- Expanding the inner product isolates the two norm squares and the mixed term.
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
    have hleft :
        inner ℝ (G₁ - G₂) G₂ = inner ℝ G₁ G₂ - ‖G₂‖ ^ (2 : ℕ) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hright :
        inner ℝ (G₁ - G₂) G₁ = ‖G₁‖ ^ (2 : ℕ) - inner ℝ G₂ G₁ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hleft, hright, real_inner_comm G₂ G₁]
    ring
  have hcs : inner ℝ G₁ G₂ ≤ ‖G₁‖ * ‖G₂‖ := by
    -- Cauchy--Schwarz bounds the mixed inner product by the product of the norms.
    exact real_inner_le_norm G₁ G₂
  rw [hstep, hinner] at hsum
  have hcore :
      (1 / (L₁ : ℝ)) * ‖G₁‖ ^ (2 : ℕ) +
          (1 / (L₂ : ℝ)) * ‖G₂‖ ^ (2 : ℕ) ≤
        ((1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ))) * inner ℝ G₁ G₂ := by
    nlinarith
  have hcoeff_nonneg : 0 ≤ (1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ)) := by
    exact add_nonneg
      (one_div_nonneg.mpr (le_of_lt L₁.2))
      (one_div_nonneg.mpr (le_of_lt L₂.2))
  have hmul := mul_le_mul_of_nonneg_left hcs hcoeff_nonneg
  exact le_trans hcore <| by
    simpa [mul_assoc, mul_left_comm, mul_comm] using! hmul

/-- The quadratic gradient-mapping estimate yields norm and normalized-norm comparisons for ordered stepsizes. -/
lemma gradient_mapping_norm_ratio_bounds
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    {L₁ L₂ : PosReal}
    (hL : L₁ ≤ L₂)
    (x : interior (effective_domain f)) :
    ‖G[L₁, f, g] x‖ ≤ ‖G[L₂, f, g] x‖ ∧
      ‖G[L₂, f, g] x‖ / (L₂ : ℝ) ≤ ‖G[L₁, f, g] x‖ / (L₁ : ℝ) := by
  let a : ℝ := ‖G[L₂, f, g] x‖
  let b : ℝ := ‖G[L₁, f, g] x‖
  have ha : 0 ≤ a := by
    dsimp [a]
    exact norm_nonneg _
  have hb : 0 ≤ b := by
    dsimp [b]
    exact norm_nonneg _
  have hquad :=
    gradient_mapping_quadratic_bound f g L₂ L₁ x
  have hquad_ab :
      (1 / (L₂ : ℝ)) * a ^ (2 : ℕ) + (1 / (L₁ : ℝ)) * b ^ (2 : ℕ) ≤
        ((1 / (L₂ : ℝ)) + (1 / (L₁ : ℝ))) * a * b := by
    simpa [a, b] using hquad
  have hquad' :
      (L₁ : ℝ) * a ^ (2 : ℕ) + (L₂ : ℝ) * b ^ (2 : ℕ) ≤
        ((L₂ : ℝ) + (L₁ : ℝ)) * a * b := by
    have hclear := hquad_ab
    -- Clear the denominators in the quadratic inequality.
    field_simp [show (L₁ : ℝ) ≠ 0 by exact L₁.2.ne',
      show (L₂ : ℝ) ≠ 0 by exact L₂.2.ne'] at hclear
    nlinarith
  have hmono : b ≤ a := by
    by_contra hba
    have hba' : a < b := lt_of_not_ge hba
    have hLb : (L₁ : ℝ) * a < (L₂ : ℝ) * b := by
      have h₁ : (L₁ : ℝ) * a < (L₁ : ℝ) * b := by
        exact mul_lt_mul_of_pos_left hba' L₁.2
      have h₂ : (L₁ : ℝ) * b ≤ (L₂ : ℝ) * b := by
        exact mul_le_mul_of_nonneg_right hL hb
      exact lt_of_lt_of_le h₁ h₂
    have hcontr :
        ((L₂ : ℝ) + (L₁ : ℝ)) * a * b <
          (L₁ : ℝ) * a ^ (2 : ℕ) + (L₂ : ℝ) * b ^ (2 : ℕ) := by
      nlinarith
    exact (not_lt_of_ge hquad') hcontr
  have hratio_num : (L₁ : ℝ) * a ≤ (L₂ : ℝ) * b := by
    by_contra hratio
    have hratio' : (L₂ : ℝ) * b < (L₁ : ℝ) * a := lt_of_not_ge hratio
    have hab_strict : b < a := by
      by_contra hab
      have hab' : a ≤ b := not_lt.mp hab
      have h₁ : (L₁ : ℝ) * a ≤ (L₁ : ℝ) * b := by
        exact mul_le_mul_of_nonneg_left hab' (le_of_lt L₁.2)
      have h₂ : (L₁ : ℝ) * b ≤ (L₂ : ℝ) * b := by
        exact mul_le_mul_of_nonneg_right hL hb
      exact (not_lt_of_ge (le_trans h₁ h₂)) hratio'
    have hcontr :
        ((L₂ : ℝ) + (L₁ : ℝ)) * a * b <
          (L₁ : ℝ) * a ^ (2 : ℕ) + (L₂ : ℝ) * b ^ (2 : ℕ) := by
      nlinarith
    exact (not_lt_of_ge hquad') hcontr
  refine ⟨?_, ?_⟩
  · simpa [a, b] using hmono
  · -- Divide the numerator inequality by the positive product `L₁ L₂`.
    refine (div_le_div_iff₀ L₂.2 L₁.2).2 ?_
    simpa [a, b, mul_comm] using hratio_num

/-- The norm of the gradient mapping is monotone nondecreasing in the positive stepsize. -/
theorem gradient_mapping_norm_monotone
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x : interior (effective_domain f)) :
    Monotone (fun L : PosReal ↦ ‖G[L, f, g] x‖) := by
  intro L₁ L₂ hL
  -- The shared scalar ratio lemma gives the norm monotonicity directly.
  exact (gradient_mapping_norm_ratio_bounds f g hL x).1

/-- At a fixed interior-domain point `y`, if the positive curvatures satisfy
`s ≤ L ≤ M` and the real weight `c` is nonnegative, then the squared gradient-mapping norm
at `s` weighted by `c / M` is at most the squared norm at `L` weighted by `c / L`. -/
theorem ProximalGradient.weighted_residual_sq_le_of_stepsize_bounds
    (y : interior (effective_domain f)) (s L : PosReal) (M c : ℝ)
    (hc : 0 ≤ c) (hsL : (s : ℝ) ≤ (L : ℝ)) (hLM : (L : ℝ) ≤ M) :
    (c / M) * ‖G[s, f, g] y‖ ^ (2 : ℕ) ≤
      (c / (L : ℝ)) * ‖G[L, f, g] y‖ ^ (2 : ℕ) := by
  have hnorm : ‖G[s, f, g] y‖ ≤ ‖G[L, f, g] y‖ :=
    gradient_mapping_norm_monotone f g y hsL
  have hsq : ‖G[s, f, g] y‖ ^ (2 : ℕ) ≤ ‖G[L, f, g] y‖ ^ (2 : ℕ) :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm
  have hcoeff : c / M ≤ c / (L : ℝ) :=
    div_le_div_of_nonneg_left hc L.2 hLM
  exact mul_le_mul hcoeff hsq (sq_nonneg _) (div_nonneg hc L.2.le)

-- Proof sketch: start from the same quadratic inequality as in part (1), divide by the positive
-- quantity `‖G_{L₂}(x)‖` in the nontrivial case, and identify the resulting interval for
-- `‖G_{L₁}(x)‖ / ‖G_{L₂}(x)‖`; this gives
-- `‖G_{L₁}(x)‖ / L₁ ≤ ‖G_{L₂}(x)‖ / L₂`.
/-- The gradient-mapping norm divided by the stepsize is antitone in the positive stepsize. -/
theorem gradient_mapping_norm_div_stepsize_antitone
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x : interior (effective_domain f)) :
    Antitone (fun L : PosReal ↦ ‖G[L, f, g] x‖ / (L : ℝ)) := by
  intro L₁ L₂ hL
  -- The same ratio lemma also gives the normalized antitonicity.
  exact (gradient_mapping_norm_ratio_bounds f g hL x).2

end

section RealDomain

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → ℝ) (g : E → EReal) (L : PosReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

/-- The real-domain proximal-gradient update is the current point minus the gradient
mapping scaled by `1 / L`. -/
lemma prox_gradient_operator_eq_sub_gradient_mapping (x : E) :
    T[L; f, g] x = x - (1 / (L : ℝ)) • G[L; f, g] x :=
  prox_grad_operator_eq_sub_gradient_mapping f.toEReal g L
    (interior_effective_domain_point_of_real f x)

/-- The difference of the forward-gradient inputs equals the difference of the
proximal-gradient updates plus the difference of the residual gaps `G_L - ∇f` scaled
by `1 / L`. -/
lemma prox_gradient_forward_difference_eq_step_add_residual_gap (x y : E) :
    (x - (1 / (L : ℝ)) • ∇ f x) - (y - (1 / (L : ℝ)) • ∇ f y) =
      (T[L; f, g] x - T[L; f, g] y) +
        (1 / (L : ℝ)) •
          ((G[L; f, g] x - G[L; f, g] y) - (∇ f x - ∇ f y)) := by
  -- Rewrite each prox-gradient step as `id - (1 / L) G_L` and then collect the residual gap.
  rw [prox_gradient_operator_eq_sub_gradient_mapping]
  rw [prox_gradient_operator_eq_sub_gradient_mapping]
  simp only [sub_eq_add_neg, add_assoc]
  module

end RealDomain
