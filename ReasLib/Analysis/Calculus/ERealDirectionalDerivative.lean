/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Extended-real directional derivatives

For an extended-real-valued function on a real module, the upper right
directional derivative is the infimum of the suprema of the difference
quotients over intervals `0 < t < a`. When the quotients are monotone in
positive step size, this derivative is their infimum and their limit at zero
from the right.

A bilateral derivative exists exactly when the right-hand limits in opposite
directions exist and are negatives of each other, under the stated finiteness
condition at the base point. Further lemmas give a common positive step for two
strict upper bounds and translate bounds on a positive-step quotient into
affine upper bounds on the function value.
-/

@[expose] public section

open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The directional difference quotient of `f` at `x` in the direction `y`. -/
noncomputable def directionalDifferenceQuotientAt
    (f : E → EReal) (x y : E) (t : ℝ) : EReal :=
  (f (x + t • y) - f x) / (t : EReal)

/-- The upper one-sided directional derivative of `f` at `x` along `d`, written as the
infimum over right neighborhoods of the supremum of the difference quotients. -/
noncomputable def upperDirectionalDerivativeAt
    (f : E → EReal) (x d : E) : EReal :=
  sInf ((Set.Ioi (0 : ℝ)).image fun a : ℝ =>
    sSup {q : EReal | ∃ t : ℝ, 0 < t ∧ t < a ∧ q = directionalDifferenceQuotientAt f x d t})

/-- The one-sided directional derivative of `f` at `x` along `y` is bilateral if the right and
left directional difference quotients converge to the same extended real value. -/
def HasBilateralDirectionalDerivativeAt
    (f : E → EReal) (x y : E) : Prop :=
  ∃ L : EReal,
    Filter.Tendsto (directionalDifferenceQuotientAt f x y) (𝓝[>] (0 : ℝ)) (𝓝 L) ∧
    Filter.Tendsto (directionalDifferenceQuotientAt f x y) (𝓝[<] (0 : ℝ)) (𝓝 L)

-- Proof sketch: rewrite the left-sided quotient along `y` by substituting `t = -λ` with
-- `λ > 0`, which identifies it with the negative of the right-sided quotient along `-y`; then
-- compare the existence of matching one-sided limits.
/-- For an extended-real function on a real module with a finite value at `x`, the left directional
difference quotient along `y` is the negative of the right directional difference quotient along
`-y`. Consequently, the right directional derivative along `y` is bilateral if and only if the
right directional derivative along `-y` exists and is the negative of the one along `y`. -/
theorem bilateralDirectionalDerivative_iff_exists_neg_direction
    (f : E → EReal) (x y : E)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    (∀ L : EReal,
      Filter.Tendsto (directionalDifferenceQuotientAt f x (-y)) (𝓝[>] (0 : ℝ)) (𝓝 L) →
        Filter.Tendsto (directionalDifferenceQuotientAt f x y) (𝓝[<] (0 : ℝ)) (𝓝 (-L))) ∧
    (HasBilateralDirectionalDerivativeAt f x y ↔
      ∃ L : EReal,
        Filter.Tendsto (directionalDifferenceQuotientAt f x y) (𝓝[>] (0 : ℝ)) (𝓝 L) ∧
        Filter.Tendsto (directionalDifferenceQuotientAt f x (-y)) (𝓝[>] (0 : ℝ)) (𝓝 (-L))) := by
  clear hx
  have hpoint :
      ∀ (z : E) (t : ℝ),
        directionalDifferenceQuotientAt f x z t =
          -directionalDifferenceQuotientAt f x (-z) (-t) := by
    intro z t
    simp [directionalDifferenceQuotientAt, div_eq_mul_inv, EReal.inv_neg, neg_smul,
      smul_neg, sub_eq_add_neg]
  have hnegArgLeft :
      Filter.Tendsto (fun t : ℝ => -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ => -t) ?_ ?_
    · simpa using
        (show ContinuousWithinAt (fun t : ℝ => -t) (Set.Iio (0 : ℝ)) (0 : ℝ) by fun_prop).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using neg_pos.mpr (show t < 0 from ht)
  have hnegArgRight :
      Filter.Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ => -t) ?_ ?_
    · simpa using
        (show ContinuousWithinAt (fun t : ℝ => -t) (Set.Ioi (0 : ℝ)) (0 : ℝ) by fun_prop).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := by simpa using ht
      have : -t < (0 : ℝ) := by linarith
      exact this
  have hleft_from_right :
      ∀ L : EReal,
        Filter.Tendsto (directionalDifferenceQuotientAt f x (-y)) (𝓝[>] (0 : ℝ)) (𝓝 L) →
          Filter.Tendsto (directionalDifferenceQuotientAt f x y) (𝓝[<] (0 : ℝ)) (𝓝 (-L)) := by
    intro L hL
    have hcomp :
        Filter.Tendsto
          (fun t : ℝ => directionalDifferenceQuotientAt f x (-y) (-t))
          (𝓝[<] (0 : ℝ)) (𝓝 L) :=
      hL.comp hnegArgLeft
    have hneg :
        Filter.Tendsto
          (fun t : ℝ => -directionalDifferenceQuotientAt f x (-y) (-t))
          (𝓝[<] (0 : ℝ)) (𝓝 (-L)) :=
      hcomp.neg
    refine hneg.congr' ?_
    exact Filter.Eventually.of_forall fun t => (hpoint y t).symm
  have hright_from_left :
      ∀ L : EReal,
        Filter.Tendsto (directionalDifferenceQuotientAt f x y) (𝓝[<] (0 : ℝ)) (𝓝 L) →
          Filter.Tendsto (directionalDifferenceQuotientAt f x (-y)) (𝓝[>] (0 : ℝ)) (𝓝 (-L)) := by
    intro L hL
    have hcomp :
        Filter.Tendsto
          (fun t : ℝ => directionalDifferenceQuotientAt f x y (-t))
          (𝓝[>] (0 : ℝ)) (𝓝 L) :=
      hL.comp hnegArgRight
    have hneg :
        Filter.Tendsto
          (fun t : ℝ => -directionalDifferenceQuotientAt f x y (-t))
          (𝓝[>] (0 : ℝ)) (𝓝 (-L)) :=
      hcomp.neg
    refine hneg.congr' ?_
    exact Filter.Eventually.of_forall fun t => by simpa only [neg_neg] using (hpoint (-y) t).symm
  refine ⟨hleft_from_right, ?_⟩
  constructor
  · rintro ⟨L, hright, hleft⟩
    exact ⟨L, hright, hright_from_left L hleft⟩
  · rintro ⟨L, hright, hnegRight⟩
    exact ⟨L, hright, by simpa using hleft_from_right (-L) hnegRight⟩

/-- The upper directional derivative equals the infimum of the positive
difference quotients. -/
lemma upperDirectionalDerivativeAt_eq_sInf_of_monotoneOn
    (f : E → EReal) (x y : E)
    (hmono : MonotoneOn (directionalDifferenceQuotientAt f x y) (Set.Ioi (0 : ℝ))) :
    upperDirectionalDerivativeAt f x y =
      sInf ((Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x y t) := by
  let q : ℝ → EReal := directionalDifferenceQuotientAt f x y
  let A : Set EReal :=
    (Set.Ioi (0 : ℝ)).image fun a : ℝ =>
      sSup {r : EReal | ∃ t : ℝ, 0 < t ∧ t < a ∧ r = q t}
  have hQ_bdd :
      BddBelow ((Set.Ioi (0 : ℝ)).image fun t : ℝ => q t) := by
    refine ⟨⊥, ?_⟩
    intro z hz
    simp
  have hQ_nonempty :
      ((Set.Ioi (0 : ℝ)).image fun t : ℝ => q t).Nonempty := by
    refine ⟨q 1, ?_⟩
    refine ⟨1, by simpa, rfl⟩
  have hA_nonempty : A.Nonempty := by
    refine ⟨sSup {r : EReal | ∃ t : ℝ, 0 < t ∧ t < (1 : ℝ) ∧ r = q t}, ?_⟩
    refine ⟨1, by simpa, rfl⟩
  have hupper_le_q :
      ∀ a : ℝ, 0 < a → upperDirectionalDerivativeAt f x y ≤ q a := by
    intro a ha
    have hsInf_le :
        upperDirectionalDerivativeAt f x y ≤
          sSup {r : EReal | ∃ t : ℝ, 0 < t ∧ t < a ∧ r = q t} := by
      change sInf A ≤ _
      exact sInf_le ⟨a, ha, rfl⟩
    have hsSup_le_q :
        sSup {r : EReal | ∃ t : ℝ, 0 < t ∧ t < a ∧ r = q t} ≤ q a := by
      refine sSup_le ?_
      intro r hr
      rcases hr with ⟨t, ht0, hta, rfl⟩
      exact hmono ht0 ha (le_of_lt hta)
    exact le_trans hsInf_le hsSup_le_q
  have hq_le_upper :
      sInf ((Set.Ioi (0 : ℝ)).image fun t : ℝ => q t) ≤ upperDirectionalDerivativeAt f x y := by
    have hA_bdd : BddBelow A := ⟨⊥, by intro z hz; simp⟩
    refine le_csInf hA_nonempty ?_
    intro b hb
    rcases hb with ⟨a, ha, rfl⟩
    have ha0 : 0 < a := by
      simpa [Set.mem_Ioi] using ha
    have hhalf_pos : 0 < a / 2 := by
      nlinarith [ha0]
    have hhalf_lt : a / 2 < a := by
      nlinarith [ha0]
    have hqhalf :
        q (a / 2) ∈ {r : EReal | ∃ t : ℝ, 0 < t ∧ t < a ∧ r = q t} := by
      exact ⟨a / 2, hhalf_pos, hhalf_lt, rfl⟩
    have hqhalf_lower :
        sInf ((Set.Ioi (0 : ℝ)).image fun t : ℝ => q t) ≤ q (a / 2) := by
      exact csInf_le hQ_bdd (by exact ⟨a / 2, hhalf_pos, rfl⟩)
    exact le_trans hqhalf_lower (le_sSup hqhalf)
  have hupper_is_lower :
      ∀ b ∈ (Set.Ioi (0 : ℝ)).image fun t : ℝ => q t,
        upperDirectionalDerivativeAt f x y ≤ b := by
    intro b hb
    rcases hb with ⟨a, ha, rfl⟩
    exact hupper_le_q a ha
  have hupper_ge_q :
      upperDirectionalDerivativeAt f x y ≤
        sInf ((Set.Ioi (0 : ℝ)).image fun t : ℝ => q t) := by
    exact le_csInf hQ_nonempty hupper_is_lower
  exact le_antisymm hupper_ge_q hq_le_upper

/-- Monotone right quotients converge to the upper directional
derivative. -/
lemma tendsto_directionalDifferenceQuotientAt_of_monotoneOn
    (f : E → EReal) (x y : E)
    (hmono : MonotoneOn (directionalDifferenceQuotientAt f x y) (Set.Ioi (0 : ℝ))) :
    Filter.Tendsto (directionalDifferenceQuotientAt f x y) (𝓝[>] (0 : ℝ))
      (𝓝 (upperDirectionalDerivativeAt f x y)) := by
  have hbdd :
      BddBelow ((directionalDifferenceQuotientAt f x y) '' Set.Ioi (0 : ℝ)) := by
    refine ⟨⊥, ?_⟩
    intro z hz
    simp
  have htend :
      Filter.Tendsto (directionalDifferenceQuotientAt f x y) (𝓝[>] (0 : ℝ))
        (𝓝 (sInf ((directionalDifferenceQuotientAt f x y) '' Set.Ioi (0 : ℝ)))) :=
    MonotoneOn.tendsto_nhdsGT hmono hbdd
  -- The derivative formula identifies this order-theoretic limit with the textbook expression.
  simpa [upperDirectionalDerivativeAt_eq_sInf_of_monotoneOn
      f x y hmono] using htend

/-- The upper directional derivative vanishes in the zero direction. -/
lemma upperDirectionalDerivativeAt_zero
    (f : E → EReal) (x : E)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    upperDirectionalDerivativeAt f x 0 = 0 := by
  have hmono :
      MonotoneOn (directionalDifferenceQuotientAt f x 0) (Set.Ioi (0 : ℝ)) := by
    intro s hs t ht hst
    rw [directionalDifferenceQuotientAt, directionalDifferenceQuotientAt]
    simp [EReal.sub_self hx.1 hx.2]
  -- The zero-direction quotient family is constant, so its infimum is zero.
  rw [upperDirectionalDerivativeAt_eq_sInf_of_monotoneOn f x 0 hmono]
  simp [directionalDifferenceQuotientAt, EReal.sub_self hx.1 hx.2]

/-- Strict real upper bounds for two directional derivatives can be
realized at one common positive step. -/
lemma exists_pos_step_below_upperDirectionalDerivativeAt_bounds
    (f : E → EReal) (x y₁ y₂ : E)
    (hmono₁ : MonotoneOn (directionalDifferenceQuotientAt f x y₁) (Set.Ioi (0 : ℝ)))
    (hmono₂ : MonotoneOn (directionalDifferenceQuotientAt f x y₂) (Set.Ioi (0 : ℝ)))
    {μ ν : ℝ}
    (hμ : upperDirectionalDerivativeAt f x y₁ < (μ : EReal))
    (hν : upperDirectionalDerivativeAt f x y₂ < (ν : EReal)) :
    ∃ t : ℝ, 0 < t ∧ directionalDifferenceQuotientAt f x y₁ t < (μ : EReal) ∧
      directionalDifferenceQuotientAt f x y₂ t < (ν : EReal) := by
  let Q₁ : Set EReal := (Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x y₁ t
  let Q₂ : Set EReal := (Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x y₂ t
  have hQ₁_bdd : BddBelow Q₁ := by
    refine ⟨⊥, ?_⟩
    intro z hz
    simp [Q₁] at hz ⊢
  have hQ₂_bdd : BddBelow Q₂ := by
    refine ⟨⊥, ?_⟩
    intro z hz
    simp [Q₂] at hz ⊢
  have hQ₁_nonempty : Q₁.Nonempty := by
    refine ⟨directionalDifferenceQuotientAt f x y₁ 1, ?_⟩
    exact ⟨1, by simpa, rfl⟩
  have hQ₂_nonempty : Q₂.Nonempty := by
    refine ⟨directionalDifferenceQuotientAt f x y₂ 1, ?_⟩
    exact ⟨1, by simpa, rfl⟩
  have hμ' : sInf Q₁ < (μ : EReal) := by
    simpa [Q₁, upperDirectionalDerivativeAt_eq_sInf_of_monotoneOn f x y₁ hmono₁]
      using hμ
  have hν' : sInf Q₂ < (ν : EReal) := by
    simpa [Q₂, upperDirectionalDerivativeAt_eq_sInf_of_monotoneOn f x y₂ hmono₂]
      using hν
  rcases (csInf_lt_iff hQ₁_bdd hQ₁_nonempty).1 hμ' with ⟨q₁, hq₁mem, hq₁lt⟩
  rcases (csInf_lt_iff hQ₂_bdd hQ₂_nonempty).1 hν' with ⟨q₂, hq₂mem, hq₂lt⟩
  rcases hq₁mem with ⟨t₁, ht₁, rfl⟩
  rcases hq₂mem with ⟨t₂, ht₂, rfl⟩
  refine ⟨min t₁ t₂, lt_min (by simpa using ht₁) (by simpa using ht₂), ?_, ?_⟩
  · -- Monotonicity lets us shrink the first witness down to the common minimum step.
    exact lt_of_le_of_lt
      (hmono₁ (by simpa using lt_min (by simpa using ht₁) (by simpa using ht₂)) ht₁ (min_le_left _ _))
      hq₁lt
  · -- The same shrinking argument works for the second witness.
    exact lt_of_le_of_lt
      (hmono₂ (by simpa using lt_min (by simpa using ht₁) (by simpa using ht₂)) ht₂ (min_le_right _ _))
      hq₂lt

/-- A real upper bound on one positive-step quotient gives a real upper
bound on the corresponding function value. -/
lemma value_le_of_directionalDifferenceQuotientAt_le_real
    (f : E → EReal) (x y : E) (t : ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) (ht : 0 < t) {μ : ℝ}
    (hq : directionalDifferenceQuotientAt f x y t ≤ (μ : EReal)) :
    f (x + t • y) ≤ (((f x).toReal + t * μ : ℝ) : EReal) := by
  -- Convert the quotient bound into a real inequality once the stepped value is finite.
  by_cases hbot : f (x + t • y) = (⊥ : EReal)
  · rw [hbot]
    exact bot_le
  have htop : f (x + t • y) ≠ (⊤ : EReal) := by
    intro htop
    have hqTop : directionalDifferenceQuotientAt f x y t = (⊤ : EReal) := by
      rw [directionalDifferenceQuotientAt, htop]
      simp [hx.1]
      exact EReal.top_div_of_pos_ne_top (by exact_mod_cast ht) (by simp)
    rw [hqTop] at hq
    exact (not_le_of_gt (EReal.coe_lt_top μ) hq).elim
  have hqReal :
      ((((f (x + t • y)).toReal - (f x).toReal) / t : ℝ) : EReal) ≤ (μ : EReal) := by
    simpa [directionalDifferenceQuotientAt, EReal.coe_div, EReal.coe_sub,
      EReal.coe_toReal htop hbot, EReal.coe_toReal hx.1 hx.2] using hq
  have hqReal' : ((f (x + t • y)).toReal - (f x).toReal) / t ≤ μ := by
    exact_mod_cast hqReal
  have hvalueReal : (f (x + t • y)).toReal ≤ (f x).toReal + t * μ := by
    have htne : t ≠ 0 := ne_of_gt ht
    field_simp [htne] at hqReal' ⊢
    nlinarith
  -- Transport the bound through `toReal` only after ruling out `⊤`/`⊥`.
  rw [← EReal.coe_toReal htop hbot]
  exact_mod_cast hvalueReal

/-- At a finite base value and a positive step, a real bound on the directional
difference quotient is equivalent to the corresponding affine height bound. -/
lemma directionalDifferenceQuotientAt_le_real_iff
    (f : E → EReal) (x y : E) (t : ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) (ht : 0 < t) {μ : ℝ} :
    directionalDifferenceQuotientAt f x y t ≤ (μ : EReal) ↔
      f (x + t • y) ≤ (((f x).toReal + t * μ : ℝ) : EReal) := by
  refine ⟨value_le_of_directionalDifferenceQuotientAt_le_real f x y t hx ht, ?_⟩
  intro hvalue
  -- The quotient inequality is the same real inequality after undoing the division by `t > 0`.
  by_cases hbot : f (x + t • y) = (⊥ : EReal)
  · have hqBot : directionalDifferenceQuotientAt f x y t = (⊥ : EReal) := by
      rw [directionalDifferenceQuotientAt, hbot]
      simp [EReal.bot_div_of_pos_ne_top
        (show (0 : EReal) < ((t : ℝ) : EReal) by exact_mod_cast ht)
        (show (((t : ℝ) : EReal)) ≠ (⊤ : EReal) by simp)]
    rw [hqBot]
    exact bot_le
  have htop : f (x + t • y) ≠ (⊤ : EReal) := by
    intro htop
    rw [htop] at hvalue
    exact (not_le_of_gt (EReal.coe_lt_top _) hvalue).elim
  have hvalueReal :
      (((f (x + t • y)).toReal : ℝ) : EReal) ≤
        ((((f x).toReal + t * μ : ℝ) : ℝ) : EReal) := by
    simpa [EReal.coe_toReal htop hbot] using hvalue
  have hvalueReal' : (f (x + t • y)).toReal ≤ (f x).toReal + t * μ := by
    exact_mod_cast hvalueReal
  have hqReal :
      ((f (x + t • y)).toReal - (f x).toReal) / t ≤ μ := by
    have htne : t ≠ 0 := ne_of_gt ht
    field_simp [htne] at hvalueReal' ⊢
    nlinarith
  have hqRealE :
      ((((f (x + t • y)).toReal - (f x).toReal) / t : ℝ) : EReal) ≤ (μ : EReal) := by
    exact_mod_cast hqReal
  simpa [directionalDifferenceQuotientAt, EReal.coe_div, EReal.coe_sub,
    EReal.coe_toReal htop hbot, EReal.coe_toReal hx.1 hx.2] using hqRealE
