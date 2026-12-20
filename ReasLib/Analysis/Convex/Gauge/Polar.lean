/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Function
public import ReasLib.Algebra.Order.AffineBounds
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Star.Real
import ReasLib.Data.EReal.PositiveScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polar gauges and pairing bounds

The polar gauge at a dual vector is the infimum of the nonnegative
multipliers that bound every coordinate pairing by the corresponding
multiple of the original function. This construction yields a gauge.
For a finite gauge positive away from zero on a space with a nonzero
vector, the polar is also the supremum of the pairing-to-gauge ratios
over nonzero vectors.

The product of the gauge and its polar bounds the pairing. With the
additional norm-like symmetry assumptions, it bounds the absolute
value of the pairing.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped BigOperators

/-- The polar gauge at `xStar` is the extended-real infimum of nonnegative multipliers
`μ` for which the dot product of every `x` with `xStar` is at most `μ * k x`. -/
@[expose] noncomputable def polarGauge {n : ℕ} (k : (Fin n → ℝ) → EReal) (xStar : Fin n → ℝ) : EReal :=
  sInf {μStar : EReal | 0 ≤ μStar ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μStar * k x}

/-- A nonnegative multiplier that dominates every pairing with a dual vector bounds
the polar gauge at that vector from above. -/
theorem polarGauge_le_of_feasible {n : ℕ} {k : (Fin n → ℝ) → EReal}
    {xStar : Fin n → ℝ} {μ : EReal}
    (hμ : 0 ≤ μ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * k x) :
    polarGauge k xStar ≤ μ :=
  sInf_le hμ

/-- The polar gauge is nonnegative. -/
lemma polarGauge_nonneg {n : ℕ} {k : (Fin n → ℝ) → EReal} (xStar : Fin n → ℝ) :
    (0 : EReal) ≤ polarGauge k xStar := by
  unfold polarGauge
  refine le_sInf ?_
  intro μ hμ
  exact hμ.1

/-- The polar gauge of any function vanishes at `0`. -/
lemma polarGauge_zero {n : ℕ} (k : (Fin n → ℝ) → EReal) : polarGauge k (0 : Fin n → ℝ) = 0 := by
  unfold polarGauge
  have h0mem :
      (0 : EReal) ∈
        {μStar : EReal |
          0 ≤ μStar ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ (0 : Fin n → ℝ) : ℝ) : EReal) ≤ μStar * k x} := by
    refine ⟨le_rfl, ?_⟩
    intro x
    simp
  have h0le :
      (0 : EReal) ≤
        sInf
          {μStar : EReal |
            0 ≤ μStar ∧
              ∀ x : Fin n → ℝ, ((x ⬝ᵥ (0 : Fin n → ℝ) : ℝ) : EReal) ≤ μStar * k x} := by
    refine le_sInf ?_
    intro μ hμ
    exact hμ.1
  have hle0 :
      sInf
          {μStar : EReal |
            0 ≤ μStar ∧
              ∀ x : Fin n → ℝ, ((x ⬝ᵥ (0 : Fin n → ℝ) : ℝ) : EReal) ≤ μStar * k x} ≤
        (0 : EReal) := by
    exact sInf_le h0mem
  exact le_antisymm hle0 h0le

/-- The polar gauge never attains `⊥`. -/
lemma polarGauge_ne_bot {n : ℕ} {k : (Fin n → ℝ) → EReal} (xStar : Fin n → ℝ) :
    polarGauge k xStar ≠ (⊥ : EReal) := by
  intro hbot
  have h0le : (0 : EReal) ≤ polarGauge k xStar := polarGauge_nonneg (k := k) xStar
  have h0le' : (0 : EReal) ≤ (⊥ : EReal) := by
    calc
      (0 : EReal) ≤ polarGauge k xStar := h0le
      _ = (⊥ : EReal) := hbot
  have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
  have h0ne : (0 : EReal) ≠ (⊥ : EReal) := by simp
  exact h0ne h0eq

/-- Scaling a feasible multiplier remains feasible for the scaled dual vector. -/
lemma polarGauge_feasible_smul {n : ℕ} {k : (Fin n → ℝ) → EReal} {xStar : Fin n → ℝ}
    {μ : EReal} (hμ : 0 ≤ μ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * k x)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ((t : ℝ) : EReal) * μ ∧
      ∀ x : Fin n → ℝ,
        ((x ⬝ᵥ (t • xStar) : ℝ) : EReal) ≤ (((t : ℝ) : EReal) * μ) * k x := by
  refine ⟨?_, ?_⟩
  · exact mul_nonneg (by exact_mod_cast ht) hμ.1
  · intro x
    have hdot :
        ((x ⬝ᵥ (t • xStar) : ℝ) : EReal) =
          ((t : ℝ) : EReal) * ((x ⬝ᵥ xStar : ℝ) : EReal) := by
      simp [dotProduct_smul, smul_eq_mul, EReal.coe_mul]
    have hmul :
        ((t : ℝ) : EReal) * ((x ⬝ᵥ xStar : ℝ) : EReal) ≤
          ((t : ℝ) : EReal) * (μ * k x) :=
      mul_le_mul_of_nonneg_left (hμ.2 x) (by exact_mod_cast ht)
    have hmul' :
        ((t : ℝ) : EReal) * (μ * k x) = (((t : ℝ) : EReal) * μ) * k x := by
      simp [mul_assoc]
    simpa [hdot, hmul'] using hmul

/-- Adding feasible multipliers is feasible for the sum of dual vectors. -/
lemma polarGauge_feasible_add {n : ℕ} {k : (Fin n → ℝ) → EReal} {xStar₁ xStar₂ : Fin n → ℝ}
    {μ₁ μ₂ : EReal}
    (hμ₁ : 0 ≤ μ₁ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar₁ : ℝ) : EReal) ≤ μ₁ * k x)
    (hμ₂ : 0 ≤ μ₂ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar₂ : ℝ) : EReal) ≤ μ₂ * k x) :
    0 ≤ μ₁ + μ₂ ∧
      ∀ x : Fin n → ℝ,
        ((x ⬝ᵥ (xStar₁ + xStar₂) : ℝ) : EReal) ≤ (μ₁ + μ₂) * k x := by
  refine ⟨add_nonneg hμ₁.1 hμ₂.1, ?_⟩
  intro x
  have hdot :
      ((x ⬝ᵥ (xStar₁ + xStar₂) : ℝ) : EReal) =
        ((x ⬝ᵥ xStar₁ : ℝ) : EReal) + ((x ⬝ᵥ xStar₂ : ℝ) : EReal) := by
    simp [dotProduct_add]
  have hle : ((x ⬝ᵥ xStar₁ : ℝ) : EReal) + ((x ⬝ᵥ xStar₂ : ℝ) : EReal) ≤
      μ₁ * k x + μ₂ * k x :=
    add_le_add (hμ₁.2 x) (hμ₂.2 x)
  have hmul : μ₁ * k x + μ₂ * k x = (μ₁ + μ₂) * k x := by
    simpa using
      (EReal.right_distrib_of_nonneg (a := μ₁) (b := μ₂) (c := k x) hμ₁.1 hμ₂.1).symm
  simpa [hdot, hmul] using hle

/-- A feasible sum bounds the polar gauge of the summed dual vector. -/
private lemma polarGauge_le_of_feasible_add {n : ℕ} {k : (Fin n → ℝ) → EReal}
    {xStar₁ xStar₂ : Fin n → ℝ} {μ₁ μ₂ : EReal}
    (hμ₁ : 0 ≤ μ₁ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar₁ : ℝ) : EReal) ≤ μ₁ * k x)
    (hμ₂ : 0 ≤ μ₂ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar₂ : ℝ) : EReal) ≤ μ₂ * k x) :
    polarGauge k (xStar₁ + xStar₂) ≤ μ₁ + μ₂ := by
  exact polarGauge_le_of_feasible (polarGauge_feasible_add (xStar₁ := xStar₁) (xStar₂ := xStar₂) hμ₁ hμ₂)

/-- A feasible scaling bounds the polar gauge of the scaled dual vector. -/
private lemma polarGauge_le_of_feasible_smul {n : ℕ} {k : (Fin n → ℝ) → EReal} {xStar : Fin n → ℝ}
    {μ : EReal} (hμ : 0 ≤ μ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * k x)
    {t : ℝ} (ht : 0 ≤ t) :
    polarGauge k (t • xStar) ≤ ((t : ℝ) : EReal) * μ := by
  exact polarGauge_le_of_feasible (polarGauge_feasible_smul (xStar := xStar) (μ := μ) hμ ht)

/-- The polar gauge is positively homogeneous. -/
lemma polarGauge_posHom {n : ℕ} {k : (Fin n → ℝ) → EReal} :
    PositivelyHomogeneous (polarGauge k) := by
  intro xStar t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have htinv0 : 0 ≤ (t⁻¹ : ℝ) := inv_nonneg.mpr ht0
  have hle1 :
      ((t⁻¹ : ℝ) : EReal) * polarGauge k (t • xStar) ≤ polarGauge k xStar := by
    change
        ((t⁻¹ : ℝ) : EReal) * polarGauge k (t • xStar) ≤
          sInf
            {μ : EReal |
              0 ≤ μ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * k x}
    refine le_sInf ?_
    intro μ hμ
    have hpolar : polarGauge k (t • xStar) ≤ ((t : ℝ) : EReal) * μ :=
      polarGauge_le_of_feasible_smul hμ ht0
    have hmul :
        ((t⁻¹ : ℝ) : EReal) * polarGauge k (t • xStar) ≤
          ((t⁻¹ : ℝ) : EReal) * (((t : ℝ) : EReal) * μ) :=
      mul_le_mul_of_nonneg_left hpolar (by exact_mod_cast htinv0)
    simpa [EReal.coe_inv_mul_coe_mul_cancel_of_pos ht] using hmul
  have hle_left : polarGauge k (t • xStar) ≤ ((t : ℝ) : EReal) * polarGauge k xStar := by
    have hmul :
        ((t : ℝ) : EReal) * (((t⁻¹ : ℝ) : EReal) * polarGauge k (t • xStar)) ≤
          ((t : ℝ) : EReal) * polarGauge k xStar :=
      mul_le_mul_of_nonneg_left hle1 (by exact_mod_cast ht0)
    simpa [EReal.coe_mul_coe_inv_mul_cancel_of_pos ht] using hmul
  have hle_right : ((t : ℝ) : EReal) * polarGauge k xStar ≤ polarGauge k (t • xStar) := by
    change
        ((t : ℝ) : EReal) * polarGauge k xStar ≤
          sInf
            {μ : EReal |
              0 ≤ μ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ (t • xStar) : ℝ) : EReal) ≤ μ * k x}
    refine le_sInf ?_
    intro μ hμ
    have hμ' := polarGauge_feasible_smul (xStar := t • xStar) (μ := μ) hμ htinv0
    have hμ'' :
        0 ≤ ((t⁻¹ : ℝ) : EReal) * μ ∧
          ∀ x : Fin n → ℝ,
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (((t⁻¹ : ℝ) : EReal) * μ) * k x := by
      simpa [smul_smul, inv_mul_cancel, ht.ne', one_smul] using hμ'
    have hpolar : polarGauge k xStar ≤ ((t⁻¹ : ℝ) : EReal) * μ :=
      polarGauge_le_of_feasible hμ''
    have hmul :
        ((t : ℝ) : EReal) * polarGauge k xStar ≤
          ((t : ℝ) : EReal) * (((t⁻¹ : ℝ) : EReal) * μ) :=
      mul_le_mul_of_nonneg_left hpolar (by exact_mod_cast ht0)
    simpa [EReal.coe_mul_coe_inv_mul_cancel_of_pos ht] using hmul
  exact le_antisymm hle_left hle_right

/-- The polar gauge is subadditive. -/
lemma polarGauge_add_le {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (xStar₁ xStar₂ : Fin n → ℝ) :
    polarGauge k (xStar₁ + xStar₂) ≤ polarGauge k xStar₁ + polarGauge k xStar₂ := by
  classical
  by_cases htop1 : polarGauge k xStar₁ = ⊤
  ·
    have hbot2 : polarGauge k xStar₂ ≠ ⊥ := polarGauge_ne_bot (k := k) xStar₂
    simp [htop1, EReal.top_add_of_ne_bot hbot2]
  by_cases htop2 : polarGauge k xStar₂ = ⊤
  ·
    have hbot1 : polarGauge k xStar₁ ≠ ⊥ := polarGauge_ne_bot (k := k) xStar₁
    simp [htop2, EReal.add_top_of_ne_bot hbot1]
  have hbot1 : polarGauge k xStar₁ ≠ ⊥ := polarGauge_ne_bot (k := k) xStar₁
  have hbot2 : polarGauge k xStar₂ ≠ ⊥ := polarGauge_ne_bot (k := k) xStar₂
  set a : ℝ := (polarGauge k xStar₁).toReal
  set b : ℝ := (polarGauge k xStar₂).toReal
  have ha : polarGauge k xStar₁ = (a : EReal) := by
    simpa [a] using (EReal.coe_toReal (x := polarGauge k xStar₁) htop1 hbot1).symm
  have hb : polarGauge k xStar₂ = (b : EReal) := by
    simpa [b] using (EReal.coe_toReal (x := polarGauge k xStar₂) htop2 hbot2).symm
  have hle_eps :
      ∀ ε : ℝ, 0 < ε →
        polarGauge k (xStar₁ + xStar₂) ≤ ((a + b + ε : ℝ) : EReal) := by
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have h1_lt : polarGauge k xStar₁ < ((a + ε / 2 : ℝ) : EReal) := by
      have : (a : EReal) < ((a + ε / 2 : ℝ) : EReal) := by
        exact (EReal.coe_lt_coe_iff).2 (by linarith)
      simpa [ha] using this
    obtain ⟨μ1, hμ1mem, hμ1lt⟩ := (sInf_lt_iff).1 h1_lt
    have h2_lt : polarGauge k xStar₂ < ((b + ε / 2 : ℝ) : EReal) := by
      have : (b : EReal) < ((b + ε / 2 : ℝ) : EReal) := by
        exact (EReal.coe_lt_coe_iff).2 (by linarith)
      simpa [hb] using this
    obtain ⟨μ2, hμ2mem, hμ2lt⟩ := (sInf_lt_iff).1 h2_lt
    have hle :
        polarGauge k (xStar₁ + xStar₂) ≤ μ1 + μ2 :=
      polarGauge_le_of_feasible_add (xStar₁ := xStar₁) (xStar₂ := xStar₂) hμ1mem hμ2mem
    have hle_sum :
        μ1 + μ2 ≤ ((a + b + ε : ℝ) : EReal) := by
      have hle' :
          μ1 + μ2 ≤ ((a + ε / 2 : ℝ) : EReal) + ((b + ε / 2 : ℝ) : EReal) :=
        add_le_add (le_of_lt hμ1lt) (le_of_lt hμ2lt)
      have hsumE :
          ((a + ε / 2 : ℝ) : EReal) + ((b + ε / 2 : ℝ) : EReal) =
            ((a + b + ε : ℝ) : EReal) := by
        have hsum : (a + ε / 2) + (b + ε / 2) = a + b + ε := by ring
        exact_mod_cast hsum
      calc
        μ1 + μ2 ≤ ((a + ε / 2 : ℝ) : EReal) + ((b + ε / 2 : ℝ) : EReal) := hle'
        _ = ((a + b + ε : ℝ) : EReal) := hsumE
    exact le_trans hle hle_sum
  have htop12 : polarGauge k (xStar₁ + xStar₂) ≠ ⊤ := by
    have hle := hle_eps 1 (by norm_num)
    intro htop
    have hle' : (⊤ : EReal) ≤ ((a + b + 1 : ℝ) : EReal) := by
      simpa [htop] using hle
    exact (not_le_of_gt (EReal.coe_lt_top (a + b + 1))) hle'
  have hbot12 : polarGauge k (xStar₁ + xStar₂) ≠ ⊥ :=
    polarGauge_ne_bot (k := k) (xStar₁ + xStar₂)
  set c : ℝ := (polarGauge k (xStar₁ + xStar₂)).toReal
  have hc : polarGauge k (xStar₁ + xStar₂) = (c : EReal) := by
    simpa [c] using
      (EReal.coe_toReal (x := polarGauge k (xStar₁ + xStar₂))
          htop12 hbot12).symm
  have hcle : c ≤ a + b := by
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    have hle' := hle_eps ε hε
    have hle'' : (c : EReal) ≤ ((a + b + ε : ℝ) : EReal) := by
      simpa [hc] using hle'
    exact (EReal.coe_le_coe_iff).1 hle''
  have : (c : EReal) ≤ ((a + b : ℝ) : EReal) :=
    (EReal.coe_le_coe_iff).2 hcle
  simpa [hc, ha, hb] using this

/-- The polar gauge is a gauge. -/
lemma polarGauge_isGauge {n : ℕ} (k : (Fin n → ℝ) → EReal) : IsGauge (polarGauge k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have hconv : ConvexFunction (polarGauge k) :=
      convex_of_subadditive_posHom (hpos := polarGauge_posHom)
        (hsub := polarGauge_add_le (k := k))
        (hnotbot := by intro x; exact polarGauge_ne_bot (k := k) x)
    simpa [ConvexFunction] using hconv
  · intro x
    exact polarGauge_nonneg (k := k) x
  · intro x r hr
    by_cases hr0 : r = 0
    · simp [hr0, polarGauge_zero]
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      simpa using (polarGauge_posHom (k := k) x r hrpos)
  · exact polarGauge_zero k

/-- A feasible `μ` for the polar gauge bounds each ratio `⟪x, x⋆⟫ / k x` when `x ≠ 0`. -/
private lemma polarGauge_ratio_le_of_feasible {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k)
    (hk_finite : ∀ x, k x ≠ ⊤) (hk_pos : ∀ x, x ≠ 0 → (0 : EReal) < k x)
    {xStar : Fin n → ℝ} {μ : EReal} (hμ0 : 0 ≤ μ)
    (hμ : ∀ x, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * k x) {x : Fin n → ℝ} (hx : x ≠ 0) :
    (((x ⬝ᵥ xStar : ℝ) / (k x).toReal : ℝ) : EReal) ≤ μ := by
  classical
  by_cases hμ_top : μ = ⊤
  · simp [hμ_top]
  have hk_ne_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk x
  have hk_ne_top : k x ≠ ⊤ := hk_finite x
  have hk_eq : k x = ((k x).toReal : EReal) := by
    simpa using (EReal.coe_toReal (x := k x) hk_ne_top hk_ne_bot).symm
  have hμ_ne_bot : μ ≠ (⊥ : EReal) := by
    have hbot0 : (⊥ : EReal) < (0 : EReal) := by simp
    have hbotμ : (⊥ : EReal) < μ := lt_of_lt_of_le hbot0 hμ0
    exact ne_of_gt hbotμ
  have hμ_eq : μ = ((μ.toReal : ℝ) : EReal) := by
    simpa using (EReal.coe_toReal (x := μ) hμ_top hμ_ne_bot).symm
  have hμx : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * k x := hμ x
  have hμx' :
      ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((μ.toReal : ℝ) : EReal) * ((k x).toReal : EReal) := by
    have hμx' := hμx
    rw [hμ_eq, hk_eq] at hμx'
    exact hμx'
  have hμx'' :
      ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((μ.toReal * (k x).toReal : ℝ) : EReal) := by
    simpa [EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using hμx'
  have hμx_real :
      (x ⬝ᵥ xStar : ℝ) ≤ μ.toReal * (k x).toReal :=
    (EReal.coe_le_coe_iff).1 hμx''
  have hnonneg : ∀ x, 0 ≤ k x := hk.2.1
  have h0le : (0 : EReal) ≤ k x := hnonneg x
  have hk_toReal_nonneg : 0 ≤ (k x).toReal := by
    have htoReal := EReal.toReal_le_toReal h0le (by simp) hk_ne_top
    simpa using htoReal
  have hk_toReal_ne_zero : (k x).toReal ≠ 0 := by
    intro h0
    have hk_eq' : ((k x).toReal : EReal) = k x :=
      EReal.coe_toReal (x := k x) hk_ne_top hk_ne_bot
    have hk_zero : k x = (0 : EReal) := by
      calc
        k x = ((k x).toReal : EReal) := hk_eq'.symm
        _ = (0 : EReal) := by simp [h0]
    exact (ne_of_gt (hk_pos x hx)) hk_zero
  have hk_toReal_pos : 0 < (k x).toReal :=
    lt_of_le_of_ne hk_toReal_nonneg (Ne.symm hk_toReal_ne_zero)
  have hratio_le : (x ⬝ᵥ xStar : ℝ) / (k x).toReal ≤ μ.toReal :=
    (div_le_iff₀ hk_toReal_pos).2 (by simpa [mul_comm] using hμx_real)
  have hratio_le_ereal :
      (((x ⬝ᵥ xStar : ℝ) / (k x).toReal : ℝ) : EReal) ≤ ((μ.toReal : ℝ) : EReal) := by
    exact (EReal.coe_le_coe_iff).2 hratio_le
  calc
    (((x ⬝ᵥ xStar : ℝ) / (k x).toReal : ℝ) : EReal) ≤ ((μ.toReal : ℝ) : EReal) :=
      hratio_le_ereal
    _ = μ := hμ_eq.symm

/-- A bound on the ratio yields the product bound when the coefficient is finite. -/
private lemma polarGauge_mul_le_of_ratio_le {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k)
    (hk_finite : ∀ x, k x ≠ ⊤) (hk_pos : ∀ x, x ≠ 0 → (0 : EReal) < k x)
    {xStar : Fin n → ℝ} {μ : EReal} (hμ_top : μ ≠ ⊤) (hμ_ne_bot : μ ≠ ⊥)
    {x : Fin n → ℝ} (hx : x ≠ 0)
    (hμ : (((x ⬝ᵥ xStar : ℝ) / (k x).toReal : ℝ) : EReal) ≤ μ) :
    ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * k x := by
  classical
  have hk_ne_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk x
  have hk_ne_top : k x ≠ ⊤ := hk_finite x
  have hk_eq : k x = ((k x).toReal : EReal) := by
    simpa using (EReal.coe_toReal (x := k x) hk_ne_top hk_ne_bot).symm
  have hμ_eq : μ = ((μ.toReal : ℝ) : EReal) := by
    simpa using (EReal.coe_toReal (x := μ) hμ_top hμ_ne_bot).symm
  have hnonneg : ∀ x, 0 ≤ k x := hk.2.1
  have h0le : (0 : EReal) ≤ k x := hnonneg x
  have hk_toReal_nonneg : 0 ≤ (k x).toReal := by
    have htoReal := EReal.toReal_le_toReal h0le (by simp) hk_ne_top
    simpa using htoReal
  have hk_toReal_ne_zero : (k x).toReal ≠ 0 := by
    intro h0
    have hk_eq' : ((k x).toReal : EReal) = k x :=
      EReal.coe_toReal (x := k x) hk_ne_top hk_ne_bot
    have hk_zero : k x = (0 : EReal) := by
      calc
        k x = ((k x).toReal : EReal) := hk_eq'.symm
        _ = (0 : EReal) := by simp [h0]
    exact (ne_of_gt (hk_pos x hx)) hk_zero
  have hk_toReal_pos : 0 < (k x).toReal :=
    lt_of_le_of_ne hk_toReal_nonneg (Ne.symm hk_toReal_ne_zero)
  have hμ' :
      (((x ⬝ᵥ xStar : ℝ) / (k x).toReal : ℝ) : EReal) ≤ ((μ.toReal : ℝ) : EReal) := by
    have hμ' := hμ
    rw [hμ_eq] at hμ'
    exact hμ'
  have hμ_real : (x ⬝ᵥ xStar : ℝ) / (k x).toReal ≤ μ.toReal :=
    (EReal.coe_le_coe_iff).1 hμ'
  have hmul_real : (x ⬝ᵥ xStar : ℝ) ≤ μ.toReal * (k x).toReal :=
    (div_le_iff₀ hk_toReal_pos).1 hμ_real
  have hmul_ereal :
      ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((μ.toReal * (k x).toReal : ℝ) : EReal) := by
    exact (EReal.coe_le_coe_iff).2 hmul_real
  have hmul_ereal' :
      ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((μ.toReal : ℝ) : EReal) * ((k x).toReal : EReal) := by
    simpa [EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using hmul_ereal
  have hmul_eq : ((μ.toReal : ℝ) : EReal) * ((k x).toReal : EReal) = μ * k x := by
    rw [hμ_eq.symm, hk_eq.symm]
  exact hmul_ereal'.trans_eq hmul_eq

/-- For a finite-valued gauge that is positive away from zero, the polar gauge is the
extended-real supremum of the dot product divided by the gauge over nonzero vectors,
provided the space contains a nonzero vector. The quotients are taken in `ℝ`. -/
lemma polarGauge_eq_sSup_div {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k)
    (hk_finite : ∀ x, k x ≠ ⊤) (hk_pos : ∀ x, x ≠ 0 → (0 : EReal) < k x)
    (h_nonempty : ∃ x : Fin n → ℝ, x ≠ 0) (xStar : Fin n → ℝ) :
    polarGauge k xStar =
      sSup
        ((fun x : Fin n → ℝ =>
              (((x ⬝ᵥ xStar : ℝ) / (k x).toReal : ℝ) : EReal)) '' {x | x ≠ 0}) := by
  classical
  let R : Set EReal :=
    ((fun x : Fin n → ℝ => (((x ⬝ᵥ xStar : ℝ) / (k x).toReal : ℝ) : EReal)) '' {x | x ≠ 0})
  let M : Set EReal :=
    {μ : EReal | 0 ≤ μ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * k x}
  have hSup_le : sSup R ≤ sInf M := by
    refine sSup_le ?_
    intro r hr
    rcases hr with ⟨x, hx, rfl⟩
    refine le_sInf ?_
    intro μ hμ
    rcases hμ with ⟨hμ0, hμ⟩
    exact
      polarGauge_ratio_le_of_feasible (hk := hk) (hk_finite := hk_finite) (hk_pos := hk_pos)
        (xStar := xStar) hμ0 hμ hx
  have hInf_le : sInf M ≤ sSup R := by
    let μ0 : EReal := sSup R
    have hμ0_nonneg : 0 ≤ μ0 := by
      rcases h_nonempty with ⟨x0, hx0⟩
      by_cases hxStar0 : xStar = 0
      · have hrmem : (((x0 ⬝ᵥ xStar : ℝ) / (k x0).toReal : ℝ) : EReal) ∈ R := by
          exact ⟨x0, hx0, rfl⟩
        have hratio_nonneg :
            (0 : EReal) ≤ (((x0 ⬝ᵥ xStar : ℝ) / (k x0).toReal : ℝ) : EReal) := by
          simp [hxStar0]
        have hratio_le : (((x0 ⬝ᵥ xStar : ℝ) / (k x0).toReal : ℝ) : EReal) ≤ μ0 :=
          le_sSup hrmem
        exact le_trans hratio_nonneg hratio_le
      · have hxStar_ne : xStar ≠ 0 := hxStar0
        have hrmem :
            (((xStar ⬝ᵥ xStar : ℝ) / (k xStar).toReal : ℝ) : EReal) ∈ R := by
          exact ⟨xStar, hxStar_ne, rfl⟩
        have hdot_nonneg : (0 : ℝ) ≤ (xStar ⬝ᵥ xStar : ℝ) := by
          simpa using (dotProduct_self_star_nonneg (v := xStar))
        have hnonneg : ∀ x, 0 ≤ k x := hk.2.1
        have h0le : (0 : EReal) ≤ k xStar := hnonneg xStar
        have hk_toReal_nonneg : 0 ≤ (k xStar).toReal := by
          have htoReal := EReal.toReal_le_toReal h0le (by simp) (hk_finite xStar)
          simpa using htoReal
        have hratio_nonneg_real :
            (0 : ℝ) ≤ (xStar ⬝ᵥ xStar : ℝ) / (k xStar).toReal :=
          div_nonneg hdot_nonneg hk_toReal_nonneg
        have hratio_nonneg :
            (0 : EReal) ≤
              (((xStar ⬝ᵥ xStar : ℝ) / (k xStar).toReal : ℝ) : EReal) := by
          change ((0 : ℝ) : EReal) ≤
            (((xStar ⬝ᵥ xStar : ℝ) / (k xStar).toReal : ℝ) : EReal)
          exact (EReal.coe_le_coe_iff).2 hratio_nonneg_real
        have hratio_le :
            (((xStar ⬝ᵥ xStar : ℝ) / (k xStar).toReal : ℝ) : EReal) ≤ μ0 :=
          le_sSup hrmem
        exact le_trans hratio_nonneg hratio_le
    have hμ0_mem : μ0 ∈ M := by
      refine ⟨hμ0_nonneg, ?_⟩
      intro x
      by_cases hx : x = 0
      · subst hx
        have hk0 : k 0 = 0 := hk.2.2.2
        simp [hk0]
      · have hrmem :
            (((x ⬝ᵥ xStar : ℝ) / (k x).toReal : ℝ) : EReal) ∈ R := by
          exact ⟨x, hx, rfl⟩
        have hratio_le :
            (((x ⬝ᵥ xStar : ℝ) / (k x).toReal : ℝ) : EReal) ≤ μ0 :=
          le_sSup hrmem
        by_cases hμ0_top : μ0 = ⊤
        · have hkx_pos : (0 : EReal) < k x := hk_pos x hx
          have htop : (⊤ : EReal) * k x = ⊤ := EReal.top_mul_of_pos hkx_pos
          simp [hμ0_top, htop]
        · have hμ0_ne_bot : μ0 ≠ ⊥ := by
            have hbot0 : (⊥ : EReal) < (0 : EReal) := by simp
            have hbotμ0 : (⊥ : EReal) < μ0 := lt_of_lt_of_le hbot0 hμ0_nonneg
            exact ne_of_gt hbotμ0
          exact
            polarGauge_mul_le_of_ratio_le (hk := hk) (hk_finite := hk_finite) (hk_pos := hk_pos)
              (xStar := xStar) (μ := μ0) hμ0_top hμ0_ne_bot hx hratio_le
    exact sInf_le hμ0_mem
  have hSup_le' : sSup R ≤ polarGauge k xStar := by
    simpa [polarGauge, M] using hSup_le
  have hInf_le' : polarGauge k xStar ≤ sSup R := by
    simpa [polarGauge, M] using hInf_le
  exact le_antisymm hInf_le' hSup_le'

/-- Adding a positive real margin to the polar gauge bounds the pairing after
multiplication by the finite gauge value. -/
private lemma dotProduct_le_mul_polarGauge_toReal_add_eps {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k)
    (x xStar : Fin n → ℝ) (hx : k x ≠ ⊤) (hxStar : polarGauge k xStar ≠ ⊤) :
    ∀ ε > 0, (x ⬝ᵥ xStar : ℝ) ≤ ((polarGauge k xStar).toReal + ε) * (k x).toReal := by
  classical
  intro ε hε
  have hbot : polarGauge k xStar ≠ (⊥ : EReal) := polarGauge_ne_bot (k := k) xStar
  set a : ℝ := (polarGauge k xStar).toReal
  have ha : polarGauge k xStar = (a : EReal) := by
    simpa [a] using (EReal.coe_toReal (x := polarGauge k xStar) hxStar hbot).symm
  have hlt : polarGauge k xStar < ((a + ε : ℝ) : EReal) := by
    have : (a : EReal) < ((a + ε : ℝ) : EReal) := (EReal.coe_lt_coe_iff).2 (by linarith)
    simpa [ha] using this
  obtain ⟨μ', hμ'mem, hμ'lt⟩ := (sInf_lt_iff).1 hlt
  have hineq : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ' * k x := hμ'mem.2 x
  have hineq' :
      ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((a + ε : ℝ) : EReal) * k x := by
    have hμ'le : μ' ≤ ((a + ε : ℝ) : EReal) := le_of_lt hμ'lt
    have hkx_nonneg : (0 : EReal) ≤ k x := hk.2.1 x
    exact le_trans hineq (mul_le_mul_of_nonneg_right hμ'le hkx_nonneg)
  have hkx_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk x
  have hkx_eq : k x = ((k x).toReal : EReal) := by
    simpa using (EReal.coe_toReal (x := k x) hx hkx_bot).symm
  have hineq'' :
      ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((a + ε) * (k x).toReal : ℝ) := by
    have hineq'' := hineq'
    rw [hkx_eq, ← EReal.coe_mul] at hineq''
    exact hineq''
  have hreal : (x ⬝ᵥ xStar : ℝ) ≤ (a + ε) * (k x).toReal :=
    (EReal.coe_le_coe_iff).1 hineq''
  simpa [a] using hreal

/-- For finite gauge and polar gauge values, the dot product is bounded by the product
of their real values. -/
lemma dotProduct_le_mul_polarGauge_toReal {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k)
    (x xStar : Fin n → ℝ) (hx : k x ≠ ⊤) (hxStar : polarGauge k xStar ≠ ⊤) :
    (x ⬝ᵥ xStar : ℝ) ≤ (k x).toReal * (polarGauge k xStar).toReal := by
  classical
  set a : ℝ := (polarGauge k xStar).toReal
  set r : ℝ := (k x).toReal
  have hEps : ∀ ε > 0, (x ⬝ᵥ xStar : ℝ) ≤ (a + ε) * r := by
    intro ε hε
    simpa [a, r] using
      (dotProduct_le_mul_polarGauge_toReal_add_eps (hk := hk) (x := x) (xStar := xStar) hx hxStar ε hε)
  have hr0 : 0 ≤ r := by
    have hkx_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk x
    have hkx_eq : k x = (r : EReal) := by
      simpa [r] using (EReal.coe_toReal (x := k x) hx hkx_bot).symm
    have h0le : (0 : EReal) ≤ k x := hk.2.1 x
    have h0le' : (0 : EReal) ≤ (r : EReal) := by simpa [hkx_eq] using h0le
    exact (EReal.coe_le_coe_iff).1 h0le'
  simpa [a, r, mul_comm] using le_mul_of_forall_pos_add_mul hr0 hEps

/-- On the effective domains of a gauge and its polar, the dot product is bounded
by the product of their extended-real values. -/
theorem inner_le_mul_polarGauge {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k)
    (x xStar : Fin n → ℝ) (hx : k x ≠ ⊤) (hxStar : polarGauge k xStar ≠ ⊤) :
    ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ k x * polarGauge k xStar := by
  classical
  have hreal :
      (x ⬝ᵥ xStar : ℝ) ≤ (k x).toReal * (polarGauge k xStar).toReal :=
    dotProduct_le_mul_polarGauge_toReal (hk := hk) (x := x) (xStar := xStar) hx hxStar
  have hkx_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk x
  have hpol_bot : polarGauge k xStar ≠ (⊥ : EReal) := polarGauge_ne_bot (k := k) xStar
  have hkx_eq : k x = ((k x).toReal : EReal) := by
    simpa using (EReal.coe_toReal (x := k x) hx hkx_bot).symm
  have hpol_eq : polarGauge k xStar = ((polarGauge k xStar).toReal : EReal) := by
    simpa using (EReal.coe_toReal (x := polarGauge k xStar) hxStar hpol_bot).symm
  have hrealE :
      ((x ⬝ᵥ xStar : ℝ) : EReal) ≤
        ((k x).toReal * (polarGauge k xStar).toReal : ℝ) :=
    (EReal.coe_le_coe_iff).2 hreal
  have hrealE' := hrealE
  rw [EReal.coe_mul] at hrealE'
  rw [← hkx_eq, ← hpol_eq] at hrealE'
  exact hrealE'

/-- For an even, finite gauge that is positive off the origin, the absolute dot
product is bounded by the product of the gauge and its polar at every pair of vectors. -/
theorem abs_inner_le_mul_polarGauge_of_norm_like {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k)
    (hk_even : ∀ x, k (-x) = k x) (hk_finite : ∀ x, k x ≠ ⊤)
    (hk_pos : ∀ x, x ≠ 0 → (0 : EReal) < k x) (x xStar : Fin n → ℝ) :
    ((|x ⬝ᵥ xStar| : ℝ) : EReal) ≤ k x * polarGauge k xStar := by
  classical
  by_cases htop : polarGauge k xStar = ⊤
  · by_cases hx0 : x = 0
    · subst hx0
      simp [hk.2.2.2, htop]
    · have hpos : (0 : EReal) < k x := hk_pos x hx0
      have hmul : k x * polarGauge k xStar = ⊤ := by
        simpa [htop] using (EReal.mul_top_of_pos (x := k x) hpos)
      simp [hmul]
  · have hpos_real :
        (x ⬝ᵥ xStar : ℝ) ≤ (k x).toReal * (polarGauge k xStar).toReal :=
      dotProduct_le_mul_polarGauge_toReal (hk := hk) (x := x) (xStar := xStar) (hk_finite x) htop
    have hneg_real :
        ((-x) ⬝ᵥ xStar : ℝ) ≤ (k (-x)).toReal * (polarGauge k xStar).toReal :=
      dotProduct_le_mul_polarGauge_toReal (hk := hk) (x := -x) (xStar := xStar)
        (hk_finite (-x)) htop
    have hneg_real' :
        -(x ⬝ᵥ xStar : ℝ) ≤ (k x).toReal * (polarGauge k xStar).toReal := by
      simpa [hk_even] using hneg_real
    have hneg_bound :
        -((k x).toReal * (polarGauge k xStar).toReal) ≤ (x ⬝ᵥ xStar : ℝ) := by
      nlinarith [hneg_real']
    have habs :
        |x ⬝ᵥ xStar| ≤ (k x).toReal * (polarGauge k xStar).toReal :=
      (abs_le).2 ⟨hneg_bound, hpos_real⟩
    have hkx_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk x
    have hpol_bot : polarGauge k xStar ≠ (⊥ : EReal) := polarGauge_ne_bot (k := k) xStar
    have hkx_eq : k x = ((k x).toReal : EReal) := by
      simpa using (EReal.coe_toReal (x := k x) (hk_finite x) hkx_bot).symm
    have hpol_eq : polarGauge k xStar = ((polarGauge k xStar).toReal : EReal) := by
      simpa using (EReal.coe_toReal (x := polarGauge k xStar) htop hpol_bot).symm
    have habsE :
        ((|x ⬝ᵥ xStar| : ℝ) : EReal) ≤
          ((k x).toReal * (polarGauge k xStar).toReal : ℝ) :=
      (EReal.coe_le_coe_iff).2 habs
    have habsE' := habsE
    rw [EReal.coe_mul] at habsE'
    rw [← hkx_eq, ← hpol_eq] at habsE'
    exact habsE'
