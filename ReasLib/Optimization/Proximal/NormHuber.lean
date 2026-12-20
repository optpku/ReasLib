/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Huber
public import ReasLib.Optimization.Proximal.Norm
public import ReasLib.Optimization.Proximal.Envelope
public import ReasLib.Optimization.Proximal.MoreauEnvelope
public import ReasLib.Optimization.Proximal.SmoothApproximation

/-!
# Huber smoothing of the norm

The Moreau envelope of a norm is the Huber function of the norm. For
parameter `μ > 0`, it is quadratic inside the ball of radius `μ` and equals
`‖x‖ - μ / 2` outside. In a proper real inner product space, this gives a
convex smooth lower approximation to the norm with error at most `μ / 2` and
gradient Lipschitz constant `1 / μ`. The proximal point of the Huber function
weighted by `λ ≥ 0` is `(1 - λ / max ‖x‖ (μ + λ)) • x`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 6 and 10.
-/

@[expose] public section

universe u

noncomputable section

open AffineMap

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- on the quadratic Huber branch, the triangle inequality gives the
required lower bound for every penalized norm objective. -/
lemma quadratic_branch_le_penalized_norm (μ : PosReal) (x u : E) (hball : ‖x‖ ≤ μ) :
    ‖x‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) ≤ ‖u‖ + ‖x - u‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) := by
  -- The triangle inequality isolates the scalar inequality that controls the infimum.
  have hμ_pos : 0 < (μ : ℝ) := PosReal.coe_pos μ
  have hμ_ne : (μ : ℝ) ≠ 0 := hμ_pos.ne'
  have htri : ‖x‖ ≤ ‖u‖ + ‖x - u‖ := by
    calc
      ‖x‖ = ‖u + (x - u)‖ := by abel_nf
      _ ≤ ‖u‖ + ‖x - u‖ := norm_add_le _ _
  have hu_lower : ‖x‖ - ‖x - u‖ ≤ ‖u‖ := by
    linarith
  have hsplit :
      ((2 : ℝ) * μ * ‖u‖ + ‖x - u‖ ^ (2 : ℕ)) / ((2 : ℝ) * μ) =
        ‖u‖ + ‖x - u‖ ^ (2 : ℕ) / ((2 : ℝ) * μ) := by
    field_simp [hμ_ne]
  by_cases hdist : ‖x - u‖ ≤ ‖x‖
  · -- When the residual norm is no larger than `‖x‖`, both radii stay inside the ball of radius `μ`.
    have hmul : ‖x‖ ^ (2 : ℕ) ≤ ((2 : ℝ) * μ) * ‖u‖ + ‖x - u‖ ^ (2 : ℕ) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ (2 : ℝ) * μ by positivity)
    simpa [hsplit] using hdiv
  · -- Otherwise the quadratic residual term alone already dominates the quadratic Huber branch.
    have hdist_lt : ‖x‖ < ‖x - u‖ := lt_of_not_ge hdist
    have hmul : ‖x‖ ^ (2 : ℕ) ≤ ((2 : ℝ) * μ) * ‖u‖ + ‖x - u‖ ^ (2 : ℕ) := by
      have hsq : ‖x‖ ^ (2 : ℕ) ≤ ‖x - u‖ ^ (2 : ℕ) := by
        nlinarith [norm_nonneg (x - u), norm_nonneg x, hdist_lt]
      nlinarith [norm_nonneg u, hsq]
    have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ (2 : ℝ) * μ by positivity)
    simpa [hsplit] using hdiv

/-- the affine Huber branch is always below the penalized norm
objective. -/
lemma affine_branch_le_penalized_norm (μ : PosReal) (x u : E) :
    ‖x‖ - (μ : ℝ) / 2 ≤ ‖u‖ + ‖x - u‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) := by
  -- Triangle inequality again gives the linear term needed for the scalar completion.
  have hμ_pos : 0 < (μ : ℝ) := PosReal.coe_pos μ
  have hμ_ne : (μ : ℝ) ≠ 0 := hμ_pos.ne'
  have htri : ‖x‖ ≤ ‖u‖ + ‖x - u‖ := by
    calc
      ‖x‖ = ‖u + (x - u)‖ := by abel_nf
      _ ≤ ‖u‖ + ‖x - u‖ := norm_add_le _ _
  have hu_lower : ‖x‖ - ‖x - u‖ ≤ ‖u‖ := by
    linarith
  have hsq : 0 ≤ (‖x - u‖ - (μ : ℝ)) ^ (2 : ℕ) / (2 * (μ : ℝ)) := by
    positivity
  have haux : ‖x‖ - (μ : ℝ) / 2 ≤ ‖x‖ - ‖x - u‖ + ‖x - u‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) := by
    have hident :
        ‖x‖ - ‖x - u‖ + ‖x - u‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) =
          ‖x‖ - (μ : ℝ) / 2 + (‖x - u‖ - (μ : ℝ)) ^ (2 : ℕ) / (2 * (μ : ℝ)) := by
      field_simp [hμ_ne]
      ring
    rw [hident]
    linarith
  have hrewrite :
      ‖u‖ + ‖x - u‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) =
        ‖u‖ + ‖x - u‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) := rfl
  rw [hrewrite]
  linarith

/-- every penalized norm value dominates the Huber value at the same
point. -/
lemma huber_function_le_norm_penalty_penalized (μ : PosReal) (x u : E) :
    ((huber_function μ x : ℝ) : EReal) ≤
      norm_penalty 1 u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  -- Rewrite to a real inequality and then split on the Huber branch.
  rw [norm_penalty_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, huber_function_apply]
  by_cases hball : ‖x‖ ≤ μ
  · simpa [hball, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      quadratic_branch_le_penalized_norm (μ := μ) (x := x) (u := u) hball
  · simpa [hball, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      affine_branch_le_penalized_norm (μ := μ) (x := x) (u := u)

/-- the radial shrinkage candidate attains the Huber value in the
penalized norm objective. -/
lemma norm_penalty_penalized_eq_huber_at_radial_candidate (μ : PosReal) (x : E) :
    norm_penalty 1 ((1 - μ / max ‖x‖ μ) • x) +
      ((((1 / (2 * μ) : ℝ) * ‖x - ((1 - μ / max ‖x‖ μ) • x)‖ ^ (2 : ℕ)) : ℝ) : EReal) =
        ((huber_function μ x : ℝ) : EReal) := by
  -- Rewrite to a real identity and compute the candidate in the two radial regimes.
  rw [norm_penalty_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff, huber_function_apply]
  by_cases hball : ‖x‖ ≤ μ
  · have hμ_ne : (μ : ℝ) ≠ 0 := (PosReal.coe_pos μ).ne'
    rw [max_eq_right hball]
    have hcoeff : (1 - (μ : ℝ) / μ : ℝ) = 0 := by
      rw [div_self hμ_ne, sub_self]
    -- On the closed ball the candidate is the origin, so the value is purely quadratic.
    rw [ite_eq_left hball]
    simp [hcoeff]
  · have houter : μ < ‖x‖ := lt_of_not_ge hball
    have hnorm_pos : 0 < ‖x‖ := lt_trans (PosReal.coe_pos μ) houter
    have hmax : max ‖x‖ μ = ‖x‖ := max_eq_left (le_of_lt houter)
    have hcoeff_nonneg : 0 ≤ 1 - μ / ‖x‖ := by
      have hrewrite : (1 - μ / ‖x‖ : ℝ) = (‖x‖ - μ) / ‖x‖ := by
        field_simp [hnorm_pos.ne']
      rw [hrewrite]
      exact div_nonneg (by linarith) hnorm_pos.le
    have hdist_coeff_nonneg : 0 ≤ μ / ‖x‖ := by
      exact div_nonneg (le_of_lt (PosReal.coe_pos μ)) hnorm_pos.le
    have hnorm_candidate : ‖((1 - μ / ‖x‖) • x : E)‖ = ‖x‖ - μ := by
      rw [norm_smul, Real.norm_of_nonneg hcoeff_nonneg]
      field_simp [hnorm_pos.ne']
    have hsub_eq : x - ((1 - μ / ‖x‖) • x) = (μ / ‖x‖) • x := by
      calc
        x - ((1 - μ / ‖x‖) • x) = (1 : ℝ) • x - ((1 - μ / ‖x‖) • x) := by simp
        _ = ((1 : ℝ) - (1 - μ / ‖x‖)) • x := by rw [← sub_smul]
        _ = (μ / ‖x‖) • x := by
          congr 1
          field_simp [hnorm_pos.ne']
          ring
    have hdist_candidate : ‖x - ((1 - μ / ‖x‖) • x)‖ = μ := by
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg hdist_coeff_nonneg]
      have hscalar : (μ / ‖x‖ : ℝ) * ‖x‖ = μ := by
        field_simp [hnorm_pos.ne']
      exact hscalar
    -- Outside the ball the candidate has norm `‖x‖ - μ` and residual norm `μ`.
    rw [ite_eq_right hball, hmax, hnorm_candidate, hdist_candidate]
    have hquad : ((1 / (2 * (μ : ℝ)) : ℝ) * μ ^ (2 : ℕ)) = μ / 2 := by
      field_simp [((PosReal.coe_pos μ).ne')]
    rw [hquad]
    ring

/-- coercing the Huber function to `EReal` preserves its standard
piecewise formula. -/
lemma coe_huber_function_apply_piecewise (μ : PosReal) (x : E) :
    ((huber_function μ x : ℝ) : EReal) =
      if ‖x‖ ≤ μ then
        ((‖x‖ ^ (2 : ℕ) / (2 * μ) : ℝ) : EReal)
      else
        ((‖x‖ - μ / 2 : ℝ) : EReal) := by
  -- This is the real Huber formula with each branch viewed in `EReal`.
  by_cases hball : ‖x‖ ≤ μ
  · rw [huber_function_apply, ite_eq_left hball, ite_eq_left hball]
    congr 1
    ring
  · rw [huber_function_apply, ite_eq_right hball, ite_eq_right hball]

/-- In a real normed space, the Moreau envelope of the norm is the canonical Huber function viewed in `EReal`. -/
theorem moreau_envelope_norm_penalty_eq_huber_function (μ : PosReal) :
    M[μ, norm_penalty 1] = fun x : E ↦ ((huber_function μ x : ℝ) : EReal) := by
  funext x
  -- Compare the infimum with the radial candidate from both sides.
  rw [moreau_envelope_apply]
  refine le_antisymm ?_ ?_
  · calc
      ⨅ u : E, norm_penalty 1 u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
          norm_penalty 1 ((1 - μ / max ‖x‖ μ) • x) +
            ((((1 / (2 * μ) : ℝ) * ‖x - ((1 - μ / max ‖x‖ μ) • x)‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
        exact iInf_le _ ((1 - μ / max ‖x‖ μ) • x)
      _ = ((huber_function μ x : ℝ) : EReal) :=
        norm_penalty_penalized_eq_huber_at_radial_candidate (μ := μ) (x := x)
  · -- The lower bound holds for every candidate in the infimum.
    refine le_iInf ?_
    intro u
    exact huber_function_le_norm_penalty_penalized (μ := μ) (x := x) (u := u)

-- `huber_function_apply`; the displayed `EReal` identity is the same piecewise formula after
/-- In a real normed space, for `f(x) = ‖x‖` and `μ > 0`, the Moreau
envelope of `f` has the usual piecewise Huber form: it is `‖x‖² / (2 μ)` on `‖x‖ ≤ μ` and
`‖x‖ - μ / 2` on `‖x‖ > μ`. -/
theorem moreau_envelope_norm_penalty_eq_piecewise (μ : PosReal) (x : E) :
    M[μ, norm_penalty 1] x =
      if ‖x‖ ≤ μ then
        ((‖x‖ ^ (2 : ℕ) / (2 * μ) : ℝ) : EReal)
      else
        ((‖x‖ - μ / 2 : ℝ) : EReal) := by
  -- Evaluate the function identity at `x` and rewrite the Huber owner pointwise.
  calc
    M[μ, norm_penalty 1] x = ((huber_function μ x : ℝ) : EReal) := by
      simpa using congrFun (moreau_envelope_norm_penalty_eq_huber_function (E := E) μ) x
    _ = if ‖x‖ ≤ μ then
          ((‖x‖ ^ (2 : ℕ) / (2 * μ) : ℝ) : EReal)
        else
          ((‖x‖ - μ / 2 : ℝ) : EReal) :=
      coe_huber_function_apply_piecewise (μ := μ) (x := x)

/-- In a real normed space, for every `μ > 0`, the real-valued Moreau
envelope of the norm agrees pointwise with the canonical Huber function `huber_function μ`. -/
theorem moreau_envelope_norm_penalty_toReal_eq_huber_function (μ : PosReal) :
    EReal.toReal ∘ M[μ, norm_penalty 1] = (huber_function μ : E → ℝ) := by
  funext x
  -- Apply `EReal.toReal` to the `EReal`-valued identity pointwise.
  have hx : M[μ, norm_penalty 1] x = ((huber_function μ x : ℝ) : EReal) := by
    simpa using congrFun (moreau_envelope_norm_penalty_eq_huber_function (E := E) μ) x
  simpa [Function.comp] using congrArg EReal.toReal hx

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- On a proper real inner-product space, for every positive parameter `μ`,
`huber_function μ` is a convex lower approximation of the norm, with pointwise
error at most `μ / 2` and global smoothness constant `1 / μ`. -/
theorem norm_huber_is_smooth_approximation
    (μ : PosReal) :
    IsSmoothApproximation
      (fun x : E ↦ ‖x‖)
      (huber_function μ : E → ℝ)
      1
      ((1 : PosReal) / (1 + 1))
      μ := by
  have hMoreau :
      EReal.toReal ∘ M[μ, norm_penalty 1] = (huber_function μ : E → ℝ) :=
    moreau_envelope_norm_penalty_toReal_eq_huber_function μ
  have hH :
      (fun x : E ↦ (M[μ, (fun y : E ↦ ‖y‖).toEReal] x).toReal) = (huber_function μ : E → ℝ) := by
    funext x
    simpa [Function.comp, norm_penalty] using congrFun hMoreau x
  have happrox :
      IsSmoothApproximationNonneg
        (fun x : E ↦ ‖x‖)
        (fun x ↦ (M[μ, (fun y : E ↦ ‖y‖).toEReal] x).toReal)
        1
        ((1 : NNReal) / 2)
        μ := by
    have hβ : (1 : NNReal) ^ (2 : ℕ) / 2 = (1 : NNReal) / 2 := by
      norm_num
    simpa only [hβ] using
      moreau_envelope_real_is_smooth_approximation
        (fun x : E ↦ ‖x‖)
        convexOn_univ_norm
        (1 : NNReal)
        (by
          change LipschitzWith 1 norm
          simpa using (lipschitzWith_one_norm : LipschitzWith 1 (norm : E → ℝ)))
        μ
  have hhalf :
      ((((1 : NNReal) / 2 : NNReal) : ℝ)) = (((((1 : PosReal) / (1 + 1)) : PosReal) : ℝ)) := by
    norm_num [PosReal.coe_one, PosReal.coe_add, PosReal.coe_div]
  refine
    { convex := ?_
      lower_le := ?_
      upper_le := ?_
      smooth := ?_ }
  · simpa only [hH] using happrox.convex
  · intro x
    calc
      huber_function μ x = (M[μ, (fun y : E ↦ ‖y‖).toEReal] x).toReal := (congrFun hH x).symm
      _ ≤ ‖x‖ := happrox.lower_le x
  · intro x
    calc
      ‖x‖ ≤ (M[μ, (fun y : E ↦ ‖y‖).toEReal] x).toReal + ((((1 : NNReal) / 2 : NNReal) : ℝ) * (μ : ℝ)) :=
        happrox.upper_le x
      _ = huber_function μ x + ((((1 : NNReal) / 2 : NNReal) : ℝ) * (μ : ℝ)) := by
        rw [congrFun hH x]
      _ = huber_function μ x + ((((1 : PosReal) / (1 + 1) : PosReal) : ℝ) * (μ : ℝ)) := by
        rw [hhalf]
  · simpa only [hH] using! happrox.smooth

/-- The proximal map of a nonnegative scaling of the Huber function is radial
shrinkage, obtained by transporting the norm-penalty formula through the Moreau
envelope identity and the scaled Moreau proximal theorem. -/
theorem prox_scaled_huber_function_eq_singleton_shrinkage
    (μ : PosReal) (lam : ℝ) (hlam : 0 ≤ lam) (x : E) :
    prox[fun y : E ↦ ((lam * huber_function μ y : ℝ) : EReal)] x =
      {(1 - lam / max ‖x‖ (μ + lam)) • x} := by
  by_cases hzero : lam = 0
  · subst hzero
    simpa using! prox_zero_eq_singleton x
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hzero)
    let lamPos : PosReal := ⟨lam, hlam_pos⟩
    have hnorm_ne_bot : ∀ y : E, norm_penalty 1 y ≠ ⊥ := by
      intro y
      simp [norm_penalty]
    have hnorm_proper : IsProperExtendedRealFunction (norm_penalty 1 : E → EReal) := by
      refine ⟨hnorm_ne_bot, ?_⟩
      refine ⟨0, ?_⟩
      rw [mem_effective_domain]
      simp [norm_penalty]
    have hnorm_closed : LowerSemicontinuous (norm_penalty 1 : E → EReal) := by
      have hclosed_epigraph : IsClosed {p : E × ℝ | ‖p.1‖ ≤ p.2} := by
        exact isClosed_le (continuous_norm.comp continuous_fst) continuous_snd
      have hclosed_realEpigraph : IsClosed (realEpigraph (norm_penalty 1 : E → EReal)) := by
        simpa [realEpigraph, norm_penalty] using hclosed_epigraph
      exact
        (lowerSemicontinuous_iff_isClosed_real_epigraph (norm_penalty 1 : E → EReal)).2
          hclosed_realEpigraph
    have hnorm_convex : is_convex_function (norm_penalty 1 : E → EReal) := by
      rw [is_convex_function]
      have hnorm : ConvexOn ℝ Set.univ (fun y : E ↦ ‖y‖) :=
        convexOn_norm convex_univ
      have hepigraph : Convex ℝ {p : E × ℝ | p.1 ∈ Set.univ ∧ ‖p.1‖ ≤ p.2} :=
        hnorm.convex_epigraph
      simpa [realEpigraph, norm_penalty] using hepigraph
    have hscaled_norm :
        prox[(((μ + lamPos : ℝ) : EReal) • norm_penalty 1)] x =
          {lineMap x 0 (((μ + lamPos : ℝ) / max ‖x‖ (μ + lamPos : ℝ)))} := by
      have hμlam_pos : 0 < (μ + lamPos : ℝ) := add_pos μ.2 lamPos.2
      calc
        prox[(((μ + lamPos : ℝ) : EReal) • norm_penalty 1)] x
            = prox[norm_penalty (μ + lamPos : ℝ)] x := by
                refine congrArg (fun f : E → EReal ↦ prox[f] x) ?_
                ext y
                simp [norm_penalty, smul_eq_mul]
        _ = {(1 - (μ + lamPos : ℝ) / max ‖x‖ (μ + lamPos : ℝ)) • x} := by
              simpa using prox_norm_penalty_eq_singleton_shrinkage (μ + lamPos : ℝ) hμlam_pos x
        _ = {lineMap x 0 (((μ + lamPos : ℝ) / max ‖x‖ (μ + lamPos : ℝ)))} := by
              simp [AffineMap.lineMap_apply_module]
    have hscaled_huber :
        prox[fun y : E ↦ ((lam * huber_function μ y : ℝ) : EReal)] x =
          prox[((lamPos : ℝ) : EReal) • M[μ, norm_penalty 1]] x := by
      refine congrArg (fun f : E → EReal ↦ prox[f] x) ?_
      ext y
      rw [Pi.smul_apply, show M[μ, norm_penalty 1] y = ((huber_function μ y : ℝ) : EReal) from
        congrFun (moreau_envelope_norm_penalty_eq_huber_function μ) y]
      simpa [lamPos, smul_eq_mul] using (EReal.coe_mul lam (huber_function μ y))
    calc
      prox[fun y : E ↦ ((lam * huber_function μ y : ℝ) : EReal)] x
          = prox[((lamPos : ℝ) : EReal) • M[μ, norm_penalty 1]] x := hscaled_huber
      _ = {lineMap x (lineMap x 0 (((μ + lamPos : ℝ) / max ‖x‖ (μ + lamPos : ℝ))))
            ((lamPos : ℝ) / (μ + lamPos : ℝ))} := by
            exact prox_scaled_moreau_envelope_eq_singleton_of_scaled_prox_eq_singleton
              hnorm_proper hnorm_closed hnorm_convex hscaled_norm
      _ = {lineMap x 0 (((lamPos : ℝ) / max ‖x‖ (μ + lamPos : ℝ)))} := by
            rw [Set.singleton_eq_singleton_iff, lineMap_lineMap_right]
            congr 1
            have hμlam_ne : (μ + lamPos : ℝ) ≠ 0 := (add_pos μ.2 lamPos.2).ne'
            calc
              ((lamPos : ℝ) / (μ + lamPos : ℝ)) * ((μ + lamPos : ℝ) / max ‖x‖ (μ + lamPos : ℝ))
                  = (((lamPos : ℝ) / (μ + lamPos : ℝ)) * (μ + lamPos : ℝ)) /
                      max ‖x‖ (μ + lamPos : ℝ) := by rw [← mul_div_assoc]
              _ = (lamPos : ℝ) / max ‖x‖ (μ + lamPos : ℝ) := by rw [div_mul_cancel₀ _ hμlam_ne]
      _ = {(1 - lam / max ‖x‖ (μ + lam)) • x} := by
            simp [lamPos, AffineMap.lineMap_apply_module]

end

end
