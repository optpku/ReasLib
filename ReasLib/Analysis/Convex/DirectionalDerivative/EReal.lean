/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ERealDirectionalDerivative
public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.PositiveHomogeneous
public import ReasLib.Data.EReal.SMul
public import Mathlib.Tactic.Ring

/-!
# Extended-real directional derivatives of convex functions

At a finite point of an epigraph-convex function on a finite real product,
the directional difference quotient is nondecreasing in the positive step
size. Its limit as the step tends to zero exists in the extended reals
and equals the infimum over positive steps. As a function of direction,
the derivative is positively homogeneous and convex, vanishes in the zero
direction, and is bounded below by the negative derivative in the opposite
direction.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

@[expose] public section

/-- For an epigraph-convex function finite at the base point, the right directional
difference quotient is monotone in the positive step length. -/
lemma directionalDifferenceQuotientAt_monotoneOn {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x y : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    MonotoneOn (directionalDifferenceQuotientAt f x y) (Set.Ioi (0 : ℝ)) := by
  -- Use secant-slope monotonicity directly from epigraph convexity.
  change ∀ ⦃l⦄, l ∈ Set.Ioi (0 : ℝ) →
      ∀ ⦃m⦄, m ∈ Set.Ioi (0 : ℝ) →
        l ≤ m → directionalDifferenceQuotientAt f x y l ≤ directionalDifferenceQuotientAt f x y m
  intro l hl m hm hlm
  have hl0 : 0 < l := by simpa using hl
  have hm0 : 0 < m := by simpa using hm
  by_cases hEq : l = m
  · simpa [hEq]
  · have hlt : l < m := lt_of_le_of_ne hlm hEq
    have hratio_nonneg : 0 ≤ l / m := by positivity
    have hratio_le_one : l / m ≤ 1 := (div_le_one hm0).2 hlm
    have hratio_pos : 0 < l / m := by positivity
    -- Rewrite the shorter step as a convex combination of the base point and the longer step.
    have hline :
        x + l • y = (1 - l / m) • x + (l / m) • (x + m • y) := by
      ext i
      have hmne : m ≠ 0 := ne_of_gt hm0
      calc
        (x + l • y) i = x i + l * y i := by simp [smul_eq_mul]
        _ = (1 - l / m) * x i + (l / m) * (x i + m * y i) := by
          field_simp [hmne]
          ring
        _ = ((1 - l / m) • x + (l / m) • (x + m • y)) i := by
          simp [smul_eq_mul, mul_add]
    let vx : ℝ := (f x).toReal
    have hx_epi : (x, vx) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
      refine epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ))) (x := x) (μ := vx)
        (by simp) ?_
      change f x ≤ ((f x).toReal : EReal)
      rw [EReal.coe_toReal hx.1 hx.2]
    by_cases htop : f (x + m • y) = (⊤ : EReal)
    · -- If the longer-step value is `⊤`, the longer quotient is `⊤`, so the comparison is trivial.
      have hdq_top : directionalDifferenceQuotientAt f x y m = ⊤ := by
        rw [directionalDifferenceQuotientAt, htop]
        simp [hx.1]
        exact EReal.top_div_of_pos_ne_top (by exact_mod_cast hm0) (by simp)
      rw [hdq_top]
      exact le_top
    · by_cases hbot : f (x + m • y) = (⊥ : EReal)
      · -- If the longer-step value is `⊥`, every interior point of the segment lies below every
        -- real epigraph height, hence its value is also `⊥`.
        have hforall : ∀ r : ℝ, f (x + l • y) ≤ (r : EReal) := by
          intro r
          let beta : ℝ := (r - (1 - l / m) * vx) / (l / m)
          have hy_epi : (x + m • y, beta) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
            refine epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ)))
              (x := x + m • y) (μ := beta) (by simp) ?_
            rw [hbot]
            exact bot_le
          have hcombo :=
            convex_combo_mem_epigraph_aux (S := (Set.univ : Set (Fin n → ℝ)))
              (hconv := by exact convex_epigraph_of_convexFunctionOn hf)
              (hx := hx_epi) (hy := hy_epi) hratio_nonneg hratio_le_one
          have hseg :=
            (epigraph_combo_proj_aux (S := (Set.univ : Set (Fin n → ℝ))) (f := f)
              (x := x) (y := x + m • y) (μ := vx) (v := beta) (t := l / m) hcombo).2
          rw [← hline] at hseg
          have hbeta : (1 - l / m) * vx + (l / m) * beta = r := by
            have hratio_ne : l / m ≠ 0 := by positivity
            dsimp [beta]
            field_simp [hratio_ne]
            ring
          simpa [hbeta] using hseg
        have hlbot_val : f (x + l • y) = (⊥ : EReal) := by
          by_cases hltop : f (x + l • y) = (⊤ : EReal)
          · have hzero := hforall 0
            rw [hltop] at hzero
            exact (not_top_le_coe 0 hzero).elim
          · by_cases hlbot : f (x + l • y) = (⊥ : EReal)
            · exact hlbot
            · have hbelow := hforall ((f (x + l • y)).toReal - 1)
              have hbelow' :
                  (((f (x + l • y)).toReal : ℝ) : EReal) ≤
                    (((f (x + l • y)).toReal - 1 : ℝ) : EReal) := by
                simpa [EReal.coe_toReal hltop hlbot] using hbelow
              have hreal : (f (x + l • y)).toReal ≤ (f (x + l • y)).toReal - 1 := by
                exact (EReal.coe_le_coe_iff).1 hbelow'
              linarith
        have hdq_l : directionalDifferenceQuotientAt f x y l = ⊥ := by
          rw [directionalDifferenceQuotientAt, hlbot_val]
          simp
          exact EReal.bot_div_of_pos_ne_top (by exact_mod_cast hl0) (by simp)
        have hdq_m : directionalDifferenceQuotientAt f x y m = ⊥ := by
          rw [directionalDifferenceQuotientAt, hbot]
          simp
          exact EReal.bot_div_of_pos_ne_top (by exact_mod_cast hm0) (by simp)
        rw [hdq_l, hdq_m]
      · -- In the finite longer-step branch, the convex combination gives a finite real upper bound.
        let vm : ℝ := (f (x + m • y)).toReal
        have hm_epi : (x + m • y, vm) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
          refine epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ)))
            (x := x + m • y) (μ := vm) (by simp) ?_
          change f (x + m • y) ≤ ((f (x + m • y)).toReal : EReal)
          rw [EReal.coe_toReal htop hbot]
        have hcombo :=
          convex_combo_mem_epigraph_aux (S := (Set.univ : Set (Fin n → ℝ)))
            (hconv := by exact convex_epigraph_of_convexFunctionOn hf)
            (hx := hx_epi) (hy := hm_epi) hratio_nonneg hratio_le_one
        have hseg :=
          (epigraph_combo_proj_aux (S := (Set.univ : Set (Fin n → ℝ))) (f := f)
            (x := x) (y := x + m • y) (μ := vx) (v := vm) (t := l / m) hcombo).2
        rw [← hline] at hseg
        by_cases hlbot : f (x + l • y) = (⊥ : EReal)
        · -- If the shorter-step value is `⊥`, its quotient is already minimal.
          have hdq_l : directionalDifferenceQuotientAt f x y l = ⊥ := by
            rw [directionalDifferenceQuotientAt, hlbot]
            simp
            exact EReal.bot_div_of_pos_ne_top (by exact_mod_cast hl0) (by simp)
          rw [hdq_l]
          exact bot_le
        · -- Otherwise both endpoint values are finite, so the remaining comparison is real algebra.
          have hltop : f (x + l • y) ≠ (⊤ : EReal) := by
            intro hltop
            rw [hltop] at hseg
            exact (not_top_le_coe (((1 - l / m) * (f x).toReal + (l / m) * (f (x + m • y)).toReal))
              hseg)
          have hseg' :
              (((f (x + l • y)).toReal : ℝ) : EReal) ≤
                (((1 - l / m) * (f x).toReal + (l / m) * (f (x + m • y)).toReal : ℝ) : EReal) := by
            simpa [EReal.coe_toReal hltop hlbot] using hseg
          have hreal :
              (f (x + l • y)).toReal ≤
                (1 - l / m) * (f x).toReal + (l / m) * (f (x + m • y)).toReal := by
            exact_mod_cast hseg'
          have hquot_real :
              (((f (x + l • y)).toReal - (f x).toReal) / l : ℝ) ≤
                (((f (x + m • y)).toReal - (f x).toReal) / m : ℝ) := by
            have hmne : m ≠ 0 := ne_of_gt hm0
            have hlne : l ≠ 0 := ne_of_gt hl0
            field_simp [hmne, hlne] at hreal ⊢
            nlinarith
          have hquot_ereal :
              ((((f (x + l • y)).toReal - (f x).toReal) / l : ℝ) : EReal) ≤
                ((((f (x + m • y)).toReal - (f x).toReal) / m : ℝ) : EReal) := by
            exact_mod_cast hquot_real
          simpa [directionalDifferenceQuotientAt, EReal.coe_div, EReal.coe_sub,
            EReal.coe_toReal hltop hlbot, EReal.coe_toReal htop hbot, EReal.coe_toReal hx.1 hx.2]
            using hquot_ereal

/-- Rescaling the direction rescales the positive-step quotient. -/
private lemma directionalDifferenceQuotientAt_smul_rescale {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x y : Fin n → ℝ) (a t : ℝ)
    (ha : 0 < a) (ht : 0 < t) :
    directionalDifferenceQuotientAt f x (a • y) t =
      ((a : ℝ) : EReal) * directionalDifferenceQuotientAt f x y (a * t) := by
  -- Rewrite both quotients with the common numerator `f (x + (a * t) • y) - f x`.
  let z : EReal := f (x + (a * t) • y) - f x
  have haE : (0 : EReal) < (a : EReal) := by
    exact_mod_cast ha
  have ha_bot : ((a : ℝ) : EReal) ≠ ⊥ := ne_bot_of_gt haE
  have ha_top : ((a : ℝ) : EReal) ≠ ⊤ := by
    simp
  have ha_zero : ((a : ℝ) : EReal) ≠ 0 := by
    exact_mod_cast (ne_of_gt ha)
  calc
    directionalDifferenceQuotientAt f x (a • y) t = z / (t : EReal) := by
      simp [directionalDifferenceQuotientAt, z, smul_smul, mul_comm]
    _ = z * ((a : ℝ) : EReal) / (((t : ℝ) : EReal) * ((a : ℝ) : EReal)) := by
      -- Insert the cancelling factor `a / a` so the denominator matches the rescaled step.
      nth_rewrite 1 [← EReal.mul_div_mul_cancel
        (a := z) (b := (t : EReal)) (c := ((a : ℝ) : EReal)) ha_bot ha_top ha_zero]
      rw [mul_comm]
    _ = z * ((a : ℝ) : EReal) / (((a : ℝ) : EReal) * ((t : ℝ) : EReal)) := by
      rw [mul_comm ((t : ℝ) : EReal) ((a : ℝ) : EReal)]
    _ = ((a : ℝ) : EReal) * (z / (((a * t : ℝ) : EReal))) := by
      -- Now the denominator is exactly the step `a * t`, so the quotient factors cleanly.
      rw [EReal.mul_div, mul_comm z ((a : ℝ) : EReal), EReal.coe_mul, mul_comm]
    _ = ((a : ℝ) : EReal) * directionalDifferenceQuotientAt f x y (a * t) := by
      simp [directionalDifferenceQuotientAt, z]

/-- The upper directional derivative is positively homogeneous in the
direction argument. -/
lemma upperDirectionalDerivativeAt_posHom {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    PositivelyHomogeneous (upperDirectionalDerivativeAt f x) := by
  intro y a ha
  let D : (Fin n → ℝ) → EReal := upperDirectionalDerivativeAt f x
  have hscale_le :
      ∀ {c : ℝ}, 0 < c → ∀ z : Fin n → ℝ, ((c : ℝ) : EReal) * D z ≤ D (c • z) := by
    intro c hc z
    let Qz : Set EReal := (Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x z t
    have hmono_z := directionalDifferenceQuotientAt_monotoneOn f hf x z hx
    have hmono_cz := directionalDifferenceQuotientAt_monotoneOn f hf x (c • z) hx
    have hQz_bdd : BddBelow Qz := by
      refine ⟨⊥, ?_⟩
      intro q hq
      simp [Qz] at hq ⊢
    have hQc_nonempty :
        ((Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x (c • z) t).Nonempty := by
      refine ⟨directionalDifferenceQuotientAt f x (c • z) 1, ?_⟩
      exact ⟨1, by simpa, rfl⟩
    -- Compare the derivative with each quotient at the rescaled step `c * t`.
    change ((c : ℝ) : EReal) * D z ≤ upperDirectionalDerivativeAt f x (c • z)
    rw [upperDirectionalDerivativeAt_eq_sInf_of_monotoneOn f x (c • z) hmono_cz]
    refine le_csInf hQc_nonempty ?_
    intro b hb
    rcases hb with ⟨t, ht, rfl⟩
    have ht0 : 0 < t := by
      simpa using ht
    have hDz_le : D z ≤ directionalDifferenceQuotientAt f x z (c * t) := by
      change upperDirectionalDerivativeAt f x z ≤ directionalDifferenceQuotientAt f x z (c * t)
      rw [upperDirectionalDerivativeAt_eq_sInf_of_monotoneOn f x z hmono_z]
      exact csInf_le hQz_bdd (by exact ⟨c * t, mul_pos hc ht0, rfl⟩)
    have hmul :
        ((c : ℝ) : EReal) * D z ≤
          ((c : ℝ) : EReal) * directionalDifferenceQuotientAt f x z (c * t) := by
      exact mul_le_mul_of_nonneg_left hDz_le (by exact_mod_cast (le_of_lt hc) :
        (0 : EReal) ≤ ((c : ℝ) : EReal))
    -- The quotient rescaling identity converts the right-hand side to the target quotient.
    calc
      ((c : ℝ) : EReal) * D z ≤
          ((c : ℝ) : EReal) * directionalDifferenceQuotientAt f x z (c * t) := hmul
      _ = directionalDifferenceQuotientAt f x (c • z) t := by
        symm
        exact directionalDifferenceQuotientAt_smul_rescale f x z c t hc ht0
  have hforward : ((a : ℝ) : EReal) * D y ≤ D (a • y) := by
    simpa [D] using hscale_le ha y
  have hia : 0 < 1 / a := by
    positivity
  have hback_raw : (((1 / a : ℝ) : EReal) * D (a • y)) ≤ D y := by
    -- Apply the one-sided scaling inequality to the inverse scalar and the already scaled direction.
    simpa [D, smul_smul, inv_mul_cancel₀ (ne_of_gt ha)] using hscale_le hia (a • y)
  have hback_mul :
      ((a : ℝ) : EReal) * ((((1 / a : ℝ) : EReal) * D (a • y))) ≤
        ((a : ℝ) : EReal) * D y := by
    exact mul_le_mul_of_nonneg_left hback_raw (by exact_mod_cast (le_of_lt ha) :
      (0 : EReal) ≤ ((a : ℝ) : EReal))
  have hcoef : ((a : ℝ) : EReal) * (((1 / a : ℝ) : EReal)) = (1 : EReal) := by
    have hcoef_real : a * (1 / a) = (1 : ℝ) := by
      field_simp [ne_of_gt ha]
    simpa [EReal.coe_mul] using congrArg (fun r : ℝ => ((r : ℝ) : EReal)) hcoef_real
  have hcancel :
      ((a : ℝ) : EReal) * ((((1 / a : ℝ) : EReal) * D (a • y))) = D (a • y) := by
    calc
      ((a : ℝ) : EReal) * ((((1 / a : ℝ) : EReal) * D (a • y))) =
          ((((a : ℝ) : EReal) * (((1 / a : ℝ) : EReal))) * D (a • y)) := by
            rw [mul_assoc]
      _ = (1 : EReal) * D (a • y) := by
        rw [hcoef]
      _ = D (a • y) := by
        simp
  have hback : D (a • y) ≤ ((a : ℝ) : EReal) * D y := by
    -- Multiply the inverse-scaling inequality back by `a` and cancel the coefficient.
    calc
      D (a • y) = ((a : ℝ) : EReal) * ((((1 / a : ℝ) : EReal) * D (a • y))) := by
        symm
        exact hcancel
      _ ≤ ((a : ℝ) : EReal) * D y := hback_mul
  simpa only [EReal.real_smul_def] using le_antisymm hback hforward

/-- One common positive-step real bound on the endpoint quotients yields
the corresponding convex-combination real bound on the mixed quotient. -/
lemma directionalDifferenceQuotient_convexCombination_le {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x y₁ y₂ : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    {s t μ ν : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 < t)
    (hq₁ : directionalDifferenceQuotientAt f x y₁ t ≤ (μ : EReal))
    (hq₂ : directionalDifferenceQuotientAt f x y₂ t ≤ (ν : EReal)) :
    directionalDifferenceQuotientAt f x ((1 - s) • y₁ + s • y₂) t ≤
      ((((1 - s) * μ + s * ν : ℝ)) : EReal) := by
  let mix : Fin n → ℝ := (1 - s) • y₁ + s • y₂
  let α : ℝ := (f x).toReal + t * μ
  let β : ℝ := (f x).toReal + t * ν
  have hvalue₁ :
      f (x + t • y₁) ≤ (α : EReal) :=
    value_le_of_directionalDifferenceQuotientAt_le_real f x y₁ t hx ht hq₁
  have hvalue₂ :
      f (x + t • y₂) ≤ (β : EReal) :=
    value_le_of_directionalDifferenceQuotientAt_le_real f x y₂ t hx ht hq₂
  have hline :
      x + t • mix = (1 - s) • (x + t • y₁) + s • (x + t • y₂) := by
    ext i
    simp [mix, smul_eq_mul]
    ring
  have hconv :
      Convex ℝ (epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
    exact convex_epigraph_of_convexFunctionOn hf
  have hmixValue :
      f (x + t • mix) ≤ (((1 - s) * α + s * β : ℝ) : EReal) := by
    have hraw :=
      epigraph_combo_ineq_aux (S := (Set.univ : Set (Fin n → ℝ))) (f := f)
        (x := x + t • y₁) (y := x + t • y₂) (μ := α) (v := β) hconv
        (by simp) (by simp) hvalue₁ hvalue₂ hs0 hs1
    simpa [hline] using hraw
  have hcoeff :
      (1 - s) * α + s * β = (f x).toReal + t * (((1 - s) * μ + s * ν)) := by
    dsimp [α, β]
    ring
  have hmixValue' :
      f (x + t • mix) ≤
        (((f x).toReal + t * (((1 - s) * μ + s * ν)) : ℝ) : EReal) := by
    simpa [hcoeff] using hmixValue
  -- The affine value bound is converted back into the desired quotient bound.
  simpa [mix] using
    (directionalDifferenceQuotientAt_le_real_iff f x mix t hx ht).2 hmixValue'

open scoped Topology

/-- For an epigraph-convex function finite at the base point, real upper bounds on its upper
directional derivative combine linearly under convex combinations of directions. -/
lemma upperDirectionalDerivativeAt_convexCombination_le {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (y₁ y₂ : Fin n → ℝ) {s μ ν : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hμ : upperDirectionalDerivativeAt f x y₁ ≤ (μ : EReal))
    (hν : upperDirectionalDerivativeAt f x y₂ ≤ (ν : EReal)) :
    upperDirectionalDerivativeAt f x ((1 - s) • y₁ + s • y₂) ≤
      ((((1 - s) * μ + s * ν : ℝ)) : EReal) := by
  let D : (Fin n → ℝ) → EReal := upperDirectionalDerivativeAt f x
  let mix : Fin n → ℝ := (1 - s) • y₁ + s • y₂
  have hmono₁ := directionalDifferenceQuotientAt_monotoneOn f hf x y₁ hx
  have hmono₂ := directionalDifferenceQuotientAt_monotoneOn f hf x y₂ hx
  have hmonoMix := directionalDifferenceQuotientAt_monotoneOn f hf x mix hx
  -- A single positive step puts the mixed quotient below a real separator.
  by_contra hcontra
  have hcomb_lt :
      ((((1 - s) * μ + s * ν : ℝ)) : EReal) < D mix := by
    exact lt_of_not_ge hcontra
  obtain ⟨ρ, hcombρ, hρmix⟩ := EReal.exists_between_coe_real hcomb_lt
  let ε : ℝ := (ρ - ((1 - s) * μ + s * ν)) / 2
  have hcombρ_real : ((1 - s) * μ + s * ν) < ρ := by
    exact (EReal.coe_lt_coe_iff).1 hcombρ
  have hεpos : 0 < ε := by
    dsimp [ε]
    linarith
  have hy₁_lt : D y₁ < ((μ + ε : ℝ) : EReal) := by
    refine lt_of_le_of_lt hμ ?_
    exact (EReal.coe_lt_coe_iff).2 (by linarith)
  have hy₂_lt : D y₂ < ((ν + ε : ℝ) : EReal) := by
    refine lt_of_le_of_lt hν ?_
    exact (EReal.coe_lt_coe_iff).2 (by linarith)
  rcases exists_pos_step_below_upperDirectionalDerivativeAt_bounds f x y₁ y₂
      hmono₁ hmono₂ hy₁_lt hy₂_lt with ⟨t, ht, hq₁, hq₂⟩
  have hqMix :
      directionalDifferenceQuotientAt f x mix t ≤
        ((((1 - s) * (μ + ε) + s * (ν + ε) : ℝ)) : EReal) :=
    directionalDifferenceQuotient_convexCombination_le
      f hf x y₁ y₂ hx hs0 hs1 ht (le_of_lt hq₁) (le_of_lt hq₂)
  have hslack_real : (1 - s) * (μ + ε) + s * (ν + ε) < ρ := by
    dsimp [ε]
    ring_nf
    linarith
  have hqMix_ltρ : directionalDifferenceQuotientAt f x mix t < (ρ : EReal) := by
    exact lt_of_le_of_lt hqMix ((EReal.coe_lt_coe_iff).2 hslack_real)
  have hQmix_bdd :
      BddBelow ((Set.Ioi (0 : ℝ)).image fun u : ℝ => directionalDifferenceQuotientAt f x mix u) := by
    refine ⟨⊥, ?_⟩
    intro z hz
    simp at hz ⊢
  have hDmix_le_q :
      D mix ≤ directionalDifferenceQuotientAt f x mix t := by
    change upperDirectionalDerivativeAt f x mix ≤ directionalDifferenceQuotientAt f x mix t
    rw [upperDirectionalDerivativeAt_eq_sInf_of_monotoneOn f x mix hmonoMix]
    exact csInf_le hQmix_bdd (by exact ⟨t, ht, rfl⟩)
  exact (not_lt_of_ge (le_trans (le_of_lt hρmix) hDmix_le_q)) hqMix_ltρ

/-- For an epigraph-convex function finite at the base point, strict real upper bounds on
its upper directional derivative in opposite directions have nonnegative midpoint. -/
private lemma upperDirectionalDerivativeAt_midpoint_nonneg {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (y : Fin n → ℝ) {μ ν : ℝ}
    (hμ : upperDirectionalDerivativeAt f x y < (μ : EReal))
    (hν : upperDirectionalDerivativeAt f x (-y) < (ν : EReal)) :
    0 ≤ (μ + ν) / 2 := by
  have hmono_y := directionalDifferenceQuotientAt_monotoneOn f hf x y hx
  have hmono_neg := directionalDifferenceQuotientAt_monotoneOn f hf x (-y) hx
  rcases exists_pos_step_below_upperDirectionalDerivativeAt_bounds f x y (-y)
      hmono_y hmono_neg hμ hν with ⟨t, ht, hq_y, hq_neg⟩
  have hmix :
      ((1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • (-y)) = (0 : Fin n → ℝ) := by
    ext i
    simp [smul_eq_mul]
    ring
  have hmixNeg :
      ((1 - (1 / 2 : ℝ)) • y + -((1 / 2 : ℝ) • y)) = (0 : Fin n → ℝ) := by
    simpa [smul_neg] using hmix
  have hqZeroRaw :
      directionalDifferenceQuotientAt f x (((1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • (-y)) : Fin n → ℝ) t ≤
        ((((1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * ν : ℝ)) : EReal) :=
    directionalDifferenceQuotient_convexCombination_le
      (s := (1 / 2 : ℝ)) f hf x y (-y) hx (by norm_num) (by norm_num) ht
      (le_of_lt hq_y) (le_of_lt hq_neg)
  have hqZero :
      directionalDifferenceQuotientAt f x 0 t ≤ ((((1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * ν : ℝ)) : EReal) := by
    rw [show (((1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • (-y)) : Fin n → ℝ) =
        ((1 - (1 / 2 : ℝ)) • y + -((1 / 2 : ℝ) • y)) by simp [smul_neg]] at hqZeroRaw
    rw [hmixNeg] at hqZeroRaw
    exact hqZeroRaw
  have hzeroQuot :
      directionalDifferenceQuotientAt f x 0 t = 0 := by
    rw [directionalDifferenceQuotientAt]
    simp [EReal.sub_self hx.1 hx.2]
  have hmidCoeff :
      (1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * ν = (μ + ν) / 2 := by
    ring
  have hmidCoeffE :
      ((((1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * ν : ℝ)) : EReal) =
        (((μ + ν) / 2 : ℝ) : EReal) := by
    exact congrArg (fun r : ℝ => ((r : ℝ) : EReal)) hmidCoeff
  have hmidE : (0 : EReal) ≤ (((μ + ν) / 2 : ℝ) : EReal) := by
    calc
      (0 : EReal) = directionalDifferenceQuotientAt f x 0 t := by
        symm
        exact hzeroQuot
      _ ≤ ((((1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * ν : ℝ)) : EReal) := hqZero
      _ = (((μ + ν) / 2 : ℝ) : EReal) := hmidCoeffE
  have hmidE' : ((0 : ℝ) : EReal) ≤ (((μ + ν) / 2 : ℝ) : EReal) := by
    simpa using hmidE
  have hmidReal : (0 : ℝ) ≤ (μ + ν) / 2 := (EReal.coe_le_coe_iff).1 hmidE'
  exact hmidReal

/-- The upper directional derivative of an epigraph-convex function at a finite base point
is epigraph-convex as a function of direction. -/
theorem upperDirectionalDerivativeAt_convex {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    ConvexFunction (upperDirectionalDerivativeAt f x) := by
  have hconvEpigraph :
      Convex ℝ (epigraph (Set.univ : Set (Fin n → ℝ)) (upperDirectionalDerivativeAt f x)) := by
    intro p hp q hq a b ha hb hab
    have hbp1 : b ≤ 1 := by
      linarith
    have haeq : a = 1 - b := by
      linarith
    have hp' : upperDirectionalDerivativeAt f x p.1 ≤ (p.2 : EReal) := by
      simpa [epigraph] using hp.2
    have hq' : upperDirectionalDerivativeAt f x q.1 ≤ (q.2 : EReal) := by
      simpa [epigraph] using hq.2
    have hmix :
        upperDirectionalDerivativeAt f x ((1 - b) • p.1 + b • q.1) ≤
          ((((1 - b) * p.2 + b * q.2 : ℝ)) : EReal) :=
      upperDirectionalDerivativeAt_convexCombination_le f hf x hx p.1 q.1 hb hbp1 hp' hq'
    have hmem :
        (((1 - b) • p.1 + b • q.1), ((1 - b) * p.2 + b * q.2)) ∈
          epigraph (Set.univ : Set (Fin n → ℝ)) (upperDirectionalDerivativeAt f x) := by
      exact epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ)))
        (x := (1 - b) • p.1 + b • q.1) (μ := (1 - b) * p.2 + b * q.2) (by simp) hmix
    convert hmem using 1
    ext <;> simp [haeq, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  exact hconvEpigraph

/-- At a finite base point of an epigraph-convex function, the upper directional derivative
in any direction is at least the negative of the derivative in the opposite direction. -/
theorem neg_upperDirectionalDerivativeAt_neg_le {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) (y : Fin n → ℝ) :
    -(upperDirectionalDerivativeAt f x (-y)) ≤ upperDirectionalDerivativeAt f x y := by
  let D : (Fin n → ℝ) → EReal := upperDirectionalDerivativeAt f x
  by_contra hneg
  have hlt : D y < -(D (-y)) := by
    exact lt_of_not_ge hneg
  obtain ⟨μ, hDyμ, hμneg⟩ := EReal.exists_between_coe_real hlt
  have hDneg_lt :
      D (-y) < ((-μ : ℝ) : EReal) := by
    by_cases htop : D (-y) = (⊤ : EReal)
    · simpa [D, htop] using hμneg
    · by_cases hbot : D (-y) = (⊥ : EReal)
      · simpa [D, hbot] using (EReal.bot_lt_coe (-μ))
      · have hμneg' :
          (μ : EReal) < (((-(D (-y)).toReal : ℝ)) : EReal) := by
          have hnegcoe : -D (-y) = (((-(D (-y)).toReal : ℝ)) : EReal) := by
            rw [← EReal.coe_toReal htop hbot]
            simp
          simpa [hnegcoe] using hμneg
        have hμreal : μ < -(D (-y)).toReal := by
          exact (EReal.coe_lt_coe_iff).1 hμneg'
        have hnegreal : (D (-y)).toReal < -μ := by
          linarith
        have hcoe : (((D (-y)).toReal : ℝ) : EReal) = D (-y) := EReal.coe_toReal htop hbot
        have hnegrealE : (((D (-y)).toReal : ℝ) : EReal) < ((-μ : ℝ) : EReal) := by
          exact (EReal.coe_lt_coe_iff).2 hnegreal
        rw [← hcoe]
        exact hnegrealE
  obtain ⟨ν, hDnegν, hνlt⟩ := EReal.exists_between_coe_real hDneg_lt
  have hmid_nonneg :
      0 ≤ (μ + ν) / 2 :=
    upperDirectionalDerivativeAt_midpoint_nonneg f hf x hx y hDyμ hDnegν
  have hνlt_real : ν < -μ := by
    exact (EReal.coe_lt_coe_iff).1 hνlt
  have hmid_neg : (μ + ν) / 2 < 0 := by
    linarith
  exact (not_lt_of_ge hmid_nonneg) hmid_neg

/-- If `f` is convex and finite-valued at `x`, then for every direction `y` the
right directional difference quotient `λ ↦ (f (x + λ • y) - f x) / λ` is nondecreasing on
`(0, ∞)`, hence the directional derivative exists as the limit of these quotients and equals their
infimum over `λ > 0`. Moreover, the map `y ↦ f'(x;y)` is a positively homogeneous convex function,
it satisfies `f'(x;0) = 0`, and `-f'(x;-y) ≤ f'(x;y)` for every `y`. -/
theorem convex_directionalDerivative_monotone_exists_and_sublinear {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    (∀ y : Fin n → ℝ,
      MonotoneOn (directionalDifferenceQuotientAt f x y) (Set.Ioi (0 : ℝ)) ∧
      Filter.Tendsto (directionalDifferenceQuotientAt f x y) (𝓝[>] (0 : ℝ))
        (𝓝 (upperDirectionalDerivativeAt f x y)) ∧
      upperDirectionalDerivativeAt f x y =
        sInf ((Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x y t)) ∧
    PositivelyHomogeneous (upperDirectionalDerivativeAt f x) ∧
    ConvexFunction (upperDirectionalDerivativeAt f x) ∧
    upperDirectionalDerivativeAt f x 0 = 0 ∧
    ∀ y : Fin n → ℝ, -(upperDirectionalDerivativeAt f x (-y)) ≤ upperDirectionalDerivativeAt f x y := by
  refine ⟨?_, upperDirectionalDerivativeAt_posHom f hf x hx,
    upperDirectionalDerivativeAt_convex f hf x hx, upperDirectionalDerivativeAt_zero f x hx,
    neg_upperDirectionalDerivativeAt_neg_le f hf x hx⟩
  intro y
  have hmono := directionalDifferenceQuotientAt_monotoneOn f hf x y hx
  exact ⟨hmono, tendsto_directionalDifferenceQuotientAt_of_monotoneOn f x y hmono,
    upperDirectionalDerivativeAt_eq_sInf_of_monotoneOn f x y hmono⟩

namespace ERealFunction

/-- The effective domain of a function on `Fin 1 → ℝ`, pulled back along the constant
coordinate embedding of `ℝ`. -/
def scalarEffectiveDomain (f : (Fin 1 → ℝ) → EReal) : Set ℝ :=
  {x | (fun _ => x) ∈ _root_.effectiveDomain Set.univ f}

/-- A scalar is in the effective domain exactly when the function value at its constant
coordinate point is below `+∞`. -/
theorem mem_scalarEffectiveDomain {f : (Fin 1 → ℝ) → EReal} {x : ℝ} :
    x ∈ scalarEffectiveDomain f ↔ f (fun _ => x) < ⊤ := by
  simp [scalarEffectiveDomain, _root_.effectiveDomain_eq]

/-- A scalar is strictly right of the effective domain when it exceeds every domain point. -/
def IsRightOfScalarEffectiveDomain (f : (Fin 1 → ℝ) → EReal) (x : ℝ) : Prop :=
  ∀ y ∈ scalarEffectiveDomain f, y < x

/-- A scalar is strictly left of the effective domain when it is smaller than every domain point. -/
def IsLeftOfScalarEffectiveDomain (f : (Fin 1 → ℝ) → EReal) (x : ℝ) : Prop :=
  ∀ y ∈ scalarEffectiveDomain f, x < y

/-- The right derivative extension takes `+∞` strictly right of the effective domain and
`-∞` strictly left of it, testing the right branch first. Otherwise it is the upper
directional derivative in direction `1`. -/
noncomputable def rightDerivativeExtension (f : (Fin 1 → ℝ) → EReal) (x : ℝ) : EReal := by
  classical
  exact if IsRightOfScalarEffectiveDomain f x then ⊤
    else if IsLeftOfScalarEffectiveDomain f x then ⊥
    else upperDirectionalDerivativeAt f (fun _ => x) (fun _ => 1)

/-- The left derivative extension takes `+∞` strictly right of the effective domain and
`-∞` strictly left of it, testing the right branch first. Otherwise it is the negative
of the upper directional derivative in direction `-1`. -/
noncomputable def leftDerivativeExtension (f : (Fin 1 → ℝ) → EReal) (x : ℝ) : EReal := by
  classical
  exact if IsRightOfScalarEffectiveDomain f x then ⊤
    else if IsLeftOfScalarEffectiveDomain f x then ⊥
    else -upperDirectionalDerivativeAt f (fun _ => x) (fun _ => -1)

/-- At an effective-domain point, the right derivative extension is the upper directional
derivative in direction `1`. -/
theorem rightDerivativeExtension_of_mem {f : (Fin 1 → ℝ) → EReal} {x : ℝ}
    (hx : x ∈ scalarEffectiveDomain f) :
    rightDerivativeExtension f x = upperDirectionalDerivativeAt f (fun _ => x) (fun _ => 1) := by
  have hright : ¬ IsRightOfScalarEffectiveDomain f x := fun h => (lt_irrefl x) (h x hx)
  have hleft : ¬ IsLeftOfScalarEffectiveDomain f x := fun h => (lt_irrefl x) (h x hx)
  simp [rightDerivativeExtension, hright, hleft]

/-- At an effective-domain point, the left derivative extension is the negative of the upper
directional derivative in direction `-1`. -/
theorem leftDerivativeExtension_of_mem {f : (Fin 1 → ℝ) → EReal} {x : ℝ}
    (hx : x ∈ scalarEffectiveDomain f) :
    leftDerivativeExtension f x = -upperDirectionalDerivativeAt f (fun _ => x) (fun _ => -1) := by
  have hright : ¬ IsRightOfScalarEffectiveDomain f x := fun h => (lt_irrefl x) (h x hx)
  have hleft : ¬ IsLeftOfScalarEffectiveDomain f x := fun h => (lt_irrefl x) (h x hx)
  simp [leftDerivativeExtension, hright, hleft]

end ERealFunction
