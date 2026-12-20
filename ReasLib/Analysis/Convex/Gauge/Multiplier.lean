/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Polar

public import ReasLib.Analysis.Convex.Gauge.Function
import ReasLib.Algebra.Order.AffineBounds
import ReasLib.Data.EReal.PositiveScaling
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gauges from pairing inequalities

Given a weighted family of vectors, `innerMulGauge` takes the infimum of
the nonnegative multipliers for which every dot product with the family
is bounded by the corresponding scaled weight. For finite nonnegative
weights, its epigraph is an intersection of closed half-spaces, and the
resulting function is a gauge.

If two nonnegative finite weight functions bound the pairings between
their domains by their product, this construction gives a closed gauge
bounded by the first function on its domain, with polar gauge bounded by
the second on its domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped BigOperators Matrix Pointwise

/-- The feasible multipliers are the nonnegative extended reals whose weighted
values dominate every pairing of `x` with an element of `J`. -/
@[expose] def innerMulFeasible {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal) (x : Fin n → ℝ) :
    Set EReal :=
  {μ : EReal | 0 ≤ μ ∧ ∀ y : J, ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ μ * j y}

/-- The restricted multiplier gauge is the infimum of the nonnegative multipliers
that bound all pairings against the weighted family indexed by `J`. -/
@[expose] noncomputable def innerMulGauge {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal)
    (x : Fin n → ℝ) : EReal :=
  sInf (innerMulFeasible (J := J) j x)

/-- The infimum definition yields a nonnegative value. -/
lemma innerMulGauge.nonneg {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal) (x : Fin n → ℝ) :
    (0 : EReal) ≤ innerMulGauge (J := J) j x := by
  unfold innerMulGauge innerMulFeasible
  refine le_sInf ?_
  intro μ hμ
  exact hμ.1

/-- The inner-multiplier gauge never attains `⊥`. -/
lemma innerMulGauge.ne_bot {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal) (x : Fin n → ℝ) :
    innerMulGauge (J := J) j x ≠ (⊥ : EReal) := by
  intro hbot
  have h0le : (0 : EReal) ≤ innerMulGauge (J := J) j x :=
    innerMulGauge.nonneg (J := J) (j := j) (x := x)
  have h0le' := h0le
  rw [hbot] at h0le'
  have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
  exact (by simp : (0 : EReal) ≠ (⊥ : EReal)) h0eq

/-- The infimum definition yields zero at the origin. -/
lemma innerMulGauge.zero {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal) :
    innerMulGauge (J := J) j (0 : Fin n → ℝ) = 0 := by
  classical
  have h0mem : (0 : EReal) ∈ innerMulFeasible (J := J) j (0 : Fin n → ℝ) := by
    refine ⟨le_rfl, ?_⟩
    intro y
    simp
  have hle : innerMulGauge (J := J) j (0 : Fin n → ℝ) ≤ 0 := by
    unfold innerMulGauge
    exact sInf_le h0mem
  have hge : (0 : EReal) ≤ innerMulGauge (J := J) j (0 : Fin n → ℝ) :=
    innerMulGauge.nonneg (J := J) (j := j) (x := 0)
  exact le_antisymm hle hge

/-- A finite nonnegative feasible bound `h` on `H` bounds `innerMulGauge` from above on `H`,
so the gauge is finite there. -/
lemma innerMulGauge.le_on_domain_of_feasible {n : ℕ} {H J : Set (Fin n → ℝ)} (h : H → EReal) (j : J → EReal)
    (h_nonneg : ∀ x : H, (0 : EReal) ≤ h x)
    (h_ne_top : ∀ x : H, h x ≠ ⊤)
    (hineq : ∀ x : H, ∀ y : J,
      ((x.1 ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ h x * j y) :
    ∀ x : H,
      innerMulGauge (J := J) j x.1 ≤ h x ∧ innerMulGauge (J := J) j x.1 ≠ ⊤ := by
  intro x
  have hmem : h x ∈ innerMulFeasible (J := J) j x.1 := by
    refine ⟨h_nonneg x, ?_⟩
    intro y
    simpa using hineq x y
  have hle : innerMulGauge (J := J) j x.1 ≤ h x := by
    unfold innerMulGauge
    exact sInf_le hmem
  have hne : innerMulGauge (J := J) j x.1 ≠ ⊤ := by
    intro htop
    have htop' : (⊤ : EReal) ≤ h x := by simpa [htop] using hle
    have htop'' : h x = ⊤ := (top_le_iff).1 htop'
    exact (h_ne_top x) htop''
  exact ⟨hle, hne⟩

/-- For finite nonnegative weights, the multiplier gauge satisfies the defining
pairing inequalities wherever it is finite. -/
lemma innerMulGauge.dotProduct_le_mul_of_ne_top {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal)
    (j_nonneg : ∀ y : J, (0 : EReal) ≤ j y) (j_ne_top : ∀ y : J, j y ≠ ⊤) :
    ∀ x, innerMulGauge (J := J) j x ≠ ⊤ → ∀ y : J,
      ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ innerMulGauge (J := J) j x * j y := by
  classical
  intro x hx y
  set a : ℝ := (innerMulGauge (J := J) j x).toReal
  set b : ℝ := (j y).toReal
  have hk_nonneg : (0 : EReal) ≤ innerMulGauge (J := J) j x :=
    innerMulGauge.nonneg (J := J) (j := j) (x := x)
  have hk_bot : innerMulGauge (J := J) j x ≠ (⊥ : EReal) := by
    intro hbot
    have h0le := hk_nonneg
    rw [hbot] at h0le
    have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le
    have h0ne : (0 : EReal) ≠ (⊥ : EReal) := by simp
    exact h0ne h0eq
  have ha : innerMulGauge (J := J) j x = (a : EReal) := by
    simpa [a] using
      (EReal.coe_toReal (x := innerMulGauge (J := J) j x) hx hk_bot).symm
  have hj_bot : j y ≠ (⊥ : EReal) := by
    intro hbot
    have h0le : (0 : EReal) ≤ j y := j_nonneg y
    have h0le' := h0le
    rw [hbot] at h0le'
    have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
    have h0ne : (0 : EReal) ≠ (⊥ : EReal) := by simp
    exact h0ne h0eq
  have hb : j y = (b : EReal) := by
    simpa [b] using (EReal.coe_toReal (x := j y) (j_ne_top y) hj_bot).symm
  have hb0 : 0 ≤ b := by
    have h0le : (0 : EReal) ≤ j y := j_nonneg y
    have h0le' : (0 : EReal) ≤ (b : EReal) := by simpa [hb] using h0le
    exact (EReal.coe_le_coe_iff).1 h0le'
  have hEps : ∀ ε > 0, (x ⬝ᵥ (y : Fin n → ℝ) : ℝ) ≤ (a + ε) * b := by
    intro ε hε
    have hlt : innerMulGauge (J := J) j x < ((a + ε : ℝ) : EReal) := by
      have : (a : EReal) < ((a + ε : ℝ) : EReal) :=
        (EReal.coe_lt_coe_iff).2 (by linarith)
      simpa [ha] using this
    obtain ⟨μ, hμmem, hμlt⟩ := (sInf_lt_iff).1 hlt
    have hineq : ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ μ * j y := hμmem.2 y
    have hμle : μ ≤ ((a + ε : ℝ) : EReal) := le_of_lt hμlt
    have hineq' :
        ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ ((a + ε : ℝ) : EReal) * j y := by
      exact le_trans hineq (mul_le_mul_of_nonneg_right hμle (j_nonneg y))
    have hineq'' :
        ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ (((a + ε) * b : ℝ) : EReal) := by
      simpa [hb, EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using hineq'
    have hreal : (x ⬝ᵥ (y : Fin n → ℝ) : ℝ) ≤ (a + ε) * b :=
      (EReal.coe_le_coe_iff).1 hineq''
    simpa using hreal
  have hdot : (x ⬝ᵥ (y : Fin n → ℝ) : ℝ) ≤ a * b :=
    le_mul_of_forall_pos_add_mul hb0 hEps
  have hdotE : ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ ((a * b : ℝ) : EReal) := by
    exact_mod_cast hdot
  have hmulE : ((a * b : ℝ) : EReal) = innerMulGauge (J := J) j x * j y := by
    calc
      ((a * b : ℝ) : EReal) = (a : EReal) * (b : EReal) := by
        simp [EReal.coe_mul]
      _ = innerMulGauge (J := J) j x * j y := by
        simp [ha, hb, mul_comm]
  simpa [hmulE] using hdotE

/-- Scaling a feasible multiplier scales feasibility for the scaled vector. -/
lemma innerMulFeasible.smul {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal)
    {x : Fin n → ℝ} {μ : EReal} (hμ : μ ∈ innerMulFeasible (J := J) j x) {t : ℝ}
    (ht : 0 ≤ t) :
    ((t : ℝ) : EReal) * μ ∈ innerMulFeasible (J := J) j (t • x) := by
  refine ⟨?_, ?_⟩
  · exact EReal.mul_nonneg (by exact_mod_cast ht) hμ.1
  · intro y
    have hineq : ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ μ * j y := hμ.2 y
    have hmul :
        ((t : ℝ) : EReal) * ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤
          ((t : ℝ) : EReal) * (μ * j y) :=
      mul_le_mul_of_nonneg_left hineq (by exact_mod_cast ht)
    have hdot :
        ((t • x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) =
          ((t : ℝ) : EReal) * ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) := by
      simp [smul_eq_mul, EReal.coe_mul]
    have hmul' :
        ((t • x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤
          ((t : ℝ) : EReal) * (μ * j y) := by
      simpa [hdot] using hmul
    simpa [mul_assoc] using hmul'

/-- The inner-multiplier gauge is subadditive. -/
lemma innerMulGauge.add_le {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal)
    (x z : Fin n → ℝ) :
    innerMulGauge (J := J) j (x + z) ≤
      innerMulGauge (J := J) j x + innerMulGauge (J := J) j z := by
  classical
  set k : (Fin n → ℝ) → EReal := innerMulGauge (J := J) j
  by_cases hx_top : k x = ⊤
  ·
    have hz_bot : k z ≠ (⊥ : EReal) :=
      innerMulGauge.ne_bot (J := J) (j := j) z
    calc
      k (x + z) ≤ (⊤ : EReal) := le_top
      _ = (⊤ : EReal) + k z := by
            simpa using (EReal.top_add_of_ne_bot hz_bot).symm
      _ = k x + k z := by simp [k, hx_top]
  by_cases hz_top : k z = ⊤
  ·
    have hx_bot : k x ≠ (⊥ : EReal) :=
      innerMulGauge.ne_bot (J := J) (j := j) x
    calc
      k (x + z) ≤ (⊤ : EReal) := le_top
      _ = k x + (⊤ : EReal) := by
            simpa using (EReal.add_top_of_ne_bot (x := k x) hx_bot).symm
      _ = k x + k z := by simp [k, hz_top]
  set a : ℝ := (k x).toReal
  set b : ℝ := (k z).toReal
  have hkx_bot : k x ≠ (⊥ : EReal) := innerMulGauge.ne_bot (J := J) (j := j) x
  have hkz_bot : k z ≠ (⊥ : EReal) := innerMulGauge.ne_bot (J := J) (j := j) z
  have ha : k x = (a : EReal) := by
    simpa [a] using (EReal.coe_toReal (x := k x) hx_top hkx_bot).symm
  have hb : k z = (b : EReal) := by
    simpa [b] using (EReal.coe_toReal (x := k z) hz_top hkz_bot).symm
  have hle_eps : ∀ ε > 0, k (x + z) ≤ ((a + b + ε : ℝ) : EReal) := by
    intro ε hε
    have hltx : k x < ((a + ε / 2 : ℝ) : EReal) := by
      have : (a : EReal) < ((a + ε / 2 : ℝ) : EReal) :=
        (EReal.coe_lt_coe_iff).2 (by linarith)
      simpa [ha] using this
    obtain ⟨μx, hμx_mem, hμx_lt⟩ := (sInf_lt_iff).1 hltx
    have hltz : k z < ((b + ε / 2 : ℝ) : EReal) := by
      have : (b : EReal) < ((b + ε / 2 : ℝ) : EReal) :=
        (EReal.coe_lt_coe_iff).2 (by linarith)
      simpa [hb] using this
    obtain ⟨μz, hμz_mem, hμz_lt⟩ := (sInf_lt_iff).1 hltz
    have hμsum_mem : μx + μz ∈ innerMulFeasible (J := J) j (x + z) := by
      refine ⟨add_nonneg hμx_mem.1 hμz_mem.1, ?_⟩
      intro y
      have hdotE :
          (((x + z) ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) =
            (((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal)) +
              (((z ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal)) := by
        simp [EReal.coe_add]
      have hle :
          (((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal)) +
              (((z ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal)) ≤
            μx * j y + μz * j y :=
        add_le_add (hμx_mem.2 y) (hμz_mem.2 y)
      have hle' :
          (((x + z) ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤
            μx * j y + μz * j y := by
        simpa [hdotE] using hle
      have hsum :
          μx * j y + μz * j y = (μx + μz) * j y := by
        simpa using
          (EReal.right_distrib_of_nonneg (a := μx) (b := μz) (c := j y)
            hμx_mem.1 hμz_mem.1).symm
      simpa [hsum] using hle'
    have hk_le : k (x + z) ≤ μx + μz := by
      have : innerMulGauge (J := J) j (x + z) ≤ μx + μz := by
        unfold innerMulGauge
        exact sInf_le hμsum_mem
      simpa [k] using this
    have hsum_lt :
        μx + μz < ((a + b + ε : ℝ) : EReal) := by
      have hsum_lt' :
          μx + μz <
            ((a + ε / 2 : ℝ) : EReal) + ((b + ε / 2 : ℝ) : EReal) := by
        have hμz_bot : μz ≠ (⊥ : EReal) :=
          ne_bot_of_le_ne_bot (hb := by simp) (hab := hμz_mem.1)
        have htop : ((b + ε / 2 : ℝ) : EReal) ≠ ⊤ := by
          simpa using (EReal.coe_ne_top (b + ε / 2))
        exact
          EReal.add_lt_add_of_lt_of_le hμx_lt (le_of_lt hμz_lt) hμz_bot htop
      have hsumE :
          ((a : EReal) + ((ε / 2 : ℝ) : EReal)) +
              ((b : EReal) + ((ε / 2 : ℝ) : EReal)) =
            ((a + b + ε : ℝ) : EReal) := by
        have hsum : (a + ε / 2) + (b + ε / 2) = a + b + ε := by ring
        calc
          ((a : EReal) + ((ε / 2 : ℝ) : EReal)) +
              ((b : EReal) + ((ε / 2 : ℝ) : EReal)) =
              ((a + ε / 2 : ℝ) : EReal) + ((b + ε / 2 : ℝ) : EReal) := by
                simp [EReal.coe_add]
          _ = ((a + ε / 2 + (b + ε / 2) : ℝ) : EReal) := by
                simp [EReal.coe_add, add_assoc]
          _ = ((a + b + ε : ℝ) : EReal) := by
                exact_mod_cast hsum
      have hsum_lt'' :
          μx + μz <
            ((a : EReal) + ((ε / 2 : ℝ) : EReal)) +
              ((b : EReal) + ((ε / 2 : ℝ) : EReal)) := by
        simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hsum_lt'
      simpa [hsumE] using hsum_lt''
    exact le_trans hk_le (le_of_lt hsum_lt)
  have hkxz_top : k (x + z) ≠ ⊤ := by
    intro htop
    have hle := hle_eps 1 (by linarith)
    have hle' : (⊤ : EReal) ≤ ((a + b + 1 : ℝ) : EReal) := by
      simpa [k, htop] using hle
    exact (not_le_of_gt (EReal.coe_lt_top (a + b + 1))) hle'
  have hkxz_bot : k (x + z) ≠ (⊥ : EReal) :=
    innerMulGauge.ne_bot (J := J) (j := j) (x + z)
  set c : ℝ := (k (x + z)).toReal
  have hc : k (x + z) = (c : EReal) := by
    simpa [c] using (EReal.coe_toReal (x := k (x + z)) hkxz_top hkxz_bot).symm
  have hcle : c ≤ a + b := by
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    have hle := hle_eps ε hε
    have hle' : (c : EReal) ≤ ((a + b + ε : ℝ) : EReal) := by
      simpa [hc] using hle
    have hle'' : c ≤ a + b + ε := (EReal.coe_le_coe_iff).1 hle'
    simpa [add_assoc] using hle''
  have hleE : (c : EReal) ≤ ((a + b : ℝ) : EReal) :=
    (EReal.coe_le_coe_iff).2 hcle
  calc
    k (x + z) = (c : EReal) := hc
    _ ≤ ((a + b : ℝ) : EReal) := hleE
    _ = k x + k z := by
      calc
        ((a + b : ℝ) : EReal) = (a : EReal) + (b : EReal) := by
          simp [EReal.coe_add]
        _ = k x + k z := by simp [ha, hb]

/-- The inner-multiplier gauge is positively homogeneous. -/
lemma innerMulGauge.posHom {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal) :
    PositivelyHomogeneous (innerMulGauge (J := J) j) := by
  classical
  set k : (Fin n → ℝ) → EReal := innerMulGauge (J := J) j
  have hle_inv :
      ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 < t →
        ((t⁻¹ : ℝ) : EReal) * k (t • x) ≤ k x := by
    intro x t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have htinv0 : 0 ≤ (t⁻¹ : ℝ) := inv_nonneg.mpr ht0
    change
        ((t⁻¹ : ℝ) : EReal) * k (t • x) ≤
          sInf (innerMulFeasible (J := J) j x)
    refine le_sInf ?_
    intro μ hμ
    have hμ' : ((t : ℝ) : EReal) * μ ∈ innerMulFeasible (J := J) j (t • x) :=
      innerMulFeasible.smul (J := J) (j := j) (x := x) (μ := μ) hμ ht0
    have hk_le : k (t • x) ≤ ((t : ℝ) : EReal) * μ := by
      simpa [k, innerMulGauge] using (sInf_le hμ')
    have hmul :
        ((t⁻¹ : ℝ) : EReal) * k (t • x) ≤
          ((t⁻¹ : ℝ) : EReal) * (((t : ℝ) : EReal) * μ) :=
      mul_le_mul_of_nonneg_left hk_le (by exact_mod_cast htinv0)
    simpa [EReal.coe_inv_mul_coe_mul_cancel_of_pos ht] using hmul
  intro x t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hle_left : k (t • x) ≤ ((t : ℝ) : EReal) * k x := by
    have hmul :
        ((t : ℝ) : EReal) * (((t⁻¹ : ℝ) : EReal) * k (t • x)) ≤
          ((t : ℝ) : EReal) * k x :=
      mul_le_mul_of_nonneg_left (hle_inv x t ht) (by exact_mod_cast ht0)
    simpa [EReal.coe_mul_coe_inv_mul_cancel_of_pos ht] using hmul
  have hle_right : ((t : ℝ) : EReal) * k x ≤ k (t • x) := by
    have htinv : 0 < (t⁻¹ : ℝ) := inv_pos.mpr ht
    have hle_inv' :
        (((t⁻¹)⁻¹ : ℝ) : EReal) * k ((t⁻¹) • (t • x)) ≤ k (t • x) :=
      hle_inv (t • x) (t⁻¹) htinv
    simpa [smul_smul, inv_mul_cancel, ht.ne', one_smul] using hle_inv'
  exact le_antisymm hle_left hle_right

/-- The inner-multiplier gauge is a gauge. -/
lemma innerMulGauge.isGauge {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal) :
    IsGauge (innerMulGauge (J := J) j) := by
  classical
  set k : (Fin n → ℝ) → EReal := innerMulGauge (J := J) j
  have hnotbot : ∀ x, k x ≠ (⊥ : EReal) := by
    intro x
    exact innerMulGauge.ne_bot (J := J) (j := j) x
  have hconv : ConvexFunction k :=
    convex_of_subadditive_posHom (hpos := innerMulGauge.posHom (J := J) (j := j))
      (hsub := by
        intro x y
        simpa [k] using innerMulGauge.add_le (J := J) (j := j) x y)
      (hnotbot := hnotbot)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [ConvexFunction] using hconv
  · intro x
    simpa [k] using innerMulGauge.nonneg (J := J) (j := j) (x := x)
  · intro x r hr
    by_cases hr0 : r = 0
    · simp [hr0, k, innerMulGauge.zero]
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      simpa [k] using (innerMulGauge.posHom (J := J) (j := j) x r hrpos)
  · simpa [k] using innerMulGauge.zero (J := J) (j := j)

/-- For finite nonnegative weights, the epigraph is the intersection of the
nonnegative-height halfspace and the halfspaces given by the weighted pairings. -/
lemma innerMulGauge.epigraph_eq_inter_halfspaces {n : ℕ} {J : Set (Fin n → ℝ)}
    (j : J → EReal) (j_nonneg : ∀ y : J, (0 : EReal) ≤ j y)
    (j_ne_top : ∀ y : J, j y ≠ ⊤) :
    epigraph (S := (Set.univ : Set (Fin n → ℝ))) (innerMulGauge (J := J) j) =
      {p : (Fin n → ℝ) × ℝ | 0 ≤ p.2} ∩
        ⋂ y : J, {p : (Fin n → ℝ) × ℝ | dotProduct p.1 (y : Fin n → ℝ) ≤
          p.2 * (j y).toReal} := by
  classical
  ext p
  rcases p with ⟨x, μ⟩
  constructor
  · intro hp
    have hx_le : innerMulGauge (J := J) j x ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff (f := innerMulGauge (J := J) j) (x := x) (μ := μ)).1 hp
    have hμ0E : (0 : EReal) ≤ (μ : EReal) :=
      le_trans (innerMulGauge.nonneg (J := J) (j := j) (x := x)) hx_le
    have hμ0 : 0 ≤ μ := (EReal.coe_le_coe_iff).1 hμ0E
    have hx_ne_top : innerMulGauge (J := J) j x ≠ ⊤ := by
      intro htop
      have hx_le' := hx_le
      rw [htop] at hx_le'
      exact (not_le_of_gt (EReal.coe_lt_top μ)) hx_le'
    refine ⟨hμ0, ?_⟩
    refine Set.mem_iInter.2 ?_
    intro y
    have hineq :
        ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤
          innerMulGauge (J := J) j x * j y :=
      innerMulGauge.dotProduct_le_mul_of_ne_top (J := J) (j := j) j_nonneg j_ne_top x hx_ne_top y
    have hineq' :
        ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ (μ : EReal) * j y := by
      exact le_trans hineq (mul_le_mul_of_nonneg_right hx_le (j_nonneg y))
    have hj_bot : j y ≠ (⊥ : EReal) := by
      intro hbot
      have h0le : (0 : EReal) ≤ j y := j_nonneg y
      have h0le' := h0le
      rw [hbot] at h0le'
      have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
      exact (by simp : (0 : EReal) ≠ (⊥ : EReal)) h0eq
    set b : ℝ := (j y).toReal
    have hb : j y = (b : EReal) := by
      simpa [b] using (EReal.coe_toReal (x := j y) (j_ne_top y) hj_bot).symm
    have hineq'' :
        ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ ((μ * b : ℝ) : EReal) := by
      simpa [hb, EReal.coe_mul] using hineq'
    have hreal : dotProduct x (y : Fin n → ℝ) ≤ μ * b :=
      (EReal.coe_le_coe_iff).1 hineq''
    simpa [b] using hreal
  · intro hp
    rcases hp with ⟨hμ0, hp⟩
    have hμ0E : (0 : EReal) ≤ (μ : EReal) := by
      exact_mod_cast hμ0
    have hineq_real :
        ∀ y : J, dotProduct x (y : Fin n → ℝ) ≤ μ * (j y).toReal :=
      Set.mem_iInter.1 hp
    have hμmem : (μ : EReal) ∈ innerMulFeasible (J := J) j x := by
      refine ⟨hμ0E, ?_⟩
      intro y
      have hj_bot : j y ≠ (⊥ : EReal) := by
        intro hbot
        have h0le : (0 : EReal) ≤ j y := j_nonneg y
        have h0le' := h0le
        rw [hbot] at h0le'
        have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
        exact (by simp : (0 : EReal) ≠ (⊥ : EReal)) h0eq
      set b : ℝ := (j y).toReal
      have hb : j y = (b : EReal) := by
        simpa [b] using (EReal.coe_toReal (x := j y) (j_ne_top y) hj_bot).symm
      have hreal : dotProduct x (y : Fin n → ℝ) ≤ μ * b := by
        simpa [b] using hineq_real y
      have hE : ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ ((μ * b : ℝ) : EReal) := by
        exact_mod_cast hreal
      have hmulE :
          ((μ * b : ℝ) : EReal) = (μ : EReal) * j y := by
        simp [hb, EReal.coe_mul]
      simpa [hmulE] using hE
    have hle : innerMulGauge (J := J) j x ≤ (μ : EReal) := by
      unfold innerMulGauge
      exact sInf_le hμmem
    exact (mem_epigraph_univ_iff (f := innerMulGauge (J := J) j) (x := x) (μ := μ)).2 hle

/-- For finite nonnegative weights, the real-height epigraph of the multiplier gauge is closed. -/
lemma innerMulGauge.isClosed_epigraph {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal)
    (j_nonneg : ∀ y : J, (0 : EReal) ≤ j y) (j_ne_top : ∀ y : J, j y ≠ ⊤) :
    IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) (innerMulGauge (J := J) j)) := by
  classical
  have hclosed_nonneg : IsClosed {p : (Fin n → ℝ) × ℝ | 0 ≤ p.2} := by
    simpa using (isClosed_le continuous_const continuous_snd)
  have hclosed_half :
      ∀ y : J,
        IsClosed {p : (Fin n → ℝ) × ℝ |
          dotProduct p.1 (y : Fin n → ℝ) ≤ p.2 * (j y).toReal} := by
    intro y
    have hcont_left :
        Continuous (fun p : (Fin n → ℝ) × ℝ => dotProduct p.1 (y : Fin n → ℝ)) := by
      have hcont' : Continuous (fun x : Fin n → ℝ => (y : Fin n → ℝ) ⬝ᵥ x) :=
        continuous_dotProduct_const (x := (y : Fin n → ℝ))
      have hcont'' :
          Continuous (fun p : (Fin n → ℝ) × ℝ => (y : Fin n → ℝ) ⬝ᵥ p.1) :=
        hcont'.comp continuous_fst
      simpa [dotProduct_comm] using hcont''
    have hcont_right :
        Continuous (fun p : (Fin n → ℝ) × ℝ => p.2 * (j y).toReal) :=
      continuous_snd.mul continuous_const
    simpa using (isClosed_le hcont_left hcont_right)
  have hclosed_iInter :
      IsClosed (⋂ y : J,
        {p : (Fin n → ℝ) × ℝ |
          dotProduct p.1 (y : Fin n → ℝ) ≤ p.2 * (j y).toReal}) :=
    isClosed_iInter hclosed_half
  have hclosed_inter :
      IsClosed
        ({p : (Fin n → ℝ) × ℝ | 0 ≤ p.2} ∩
          ⋂ y : J,
            {p : (Fin n → ℝ) × ℝ |
              dotProduct p.1 (y : Fin n → ℝ) ≤ p.2 * (j y).toReal}) :=
    hclosed_nonneg.inter hclosed_iInter
  simpa
    [innerMulGauge.epigraph_eq_inter_halfspaces (J := J) (j := j) j_nonneg j_ne_top]
    using hclosed_inter

/-- For finite nonnegative weights `j`, the polar of the multiplier gauge
is finite on `J` and is bounded there by `j`. -/
lemma innerMulGauge.polar_le_on_domain {n : ℕ} {J : Set (Fin n → ℝ)} (j : J → EReal)
    (j_nonneg : ∀ y : J, (0 : EReal) ≤ j y) (j_ne_top : ∀ y : J, j y ≠ ⊤) :
    ∀ y : J, polarGauge (innerMulGauge (J := J) j) (y : Fin n → ℝ) ≤ j y ∧
      polarGauge (innerMulGauge (J := J) j) (y : Fin n → ℝ) ≠ ⊤ := by
  classical
  intro y
  set k : (Fin n → ℝ) → EReal := innerMulGauge (J := J) j
  by_cases hy0 : j y = 0
  · have hfeas : ∀ ε : ℝ, ε > 0 →
        (ε : EReal) ∈
          {μ : EReal |
            0 ≤ μ ∧
              ∀ x : Fin n → ℝ,
                ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ μ * k x} := by
      intro ε hε
      refine ⟨?_, ?_⟩
      · exact_mod_cast (le_of_lt hε)
      · intro x
        by_cases hkx_top : k x = ⊤
        · have hmul : ((ε : ℝ) : EReal) * k x = ⊤ := by
            simpa [hkx_top] using (EReal.coe_mul_top_of_pos (x := ε) hε)
          simp [hmul]
        · have hineq :
            ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ k x * j y :=
            innerMulGauge.dotProduct_le_mul_of_ne_top (J := J) (j := j) j_nonneg j_ne_top x hkx_top y
          have hineq0 :
              ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ (0 : EReal) := by
            simpa [k, hy0] using hineq
          have hnonneg :
              (0 : EReal) ≤ ((ε : ℝ) : EReal) * k x :=
            EReal.mul_nonneg (by exact_mod_cast (le_of_lt hε))
              (innerMulGauge.nonneg (J := J) (j := j) (x := x))
          exact le_trans hineq0 hnonneg
    have hle_eps :
        ∀ ε : ℝ, ε > 0 → polarGauge k (y : Fin n → ℝ) ≤ (ε : EReal) := by
      intro ε hε
      exact polarGauge_le_of_feasible (hfeas ε hε)
    have htop : polarGauge k (y : Fin n → ℝ) ≠ ⊤ := by
      intro htop
      have hle := hle_eps 1 (by linarith)
      have hle' : (⊤ : EReal) ≤ ((1 : ℝ) : EReal) := by
        simpa [htop] using hle
      exact (not_le_of_gt (EReal.coe_lt_top 1)) hle'
    have hbot : polarGauge k (y : Fin n → ℝ) ≠ (⊥ : EReal) :=
      polarGauge_ne_bot (k := k) (y : Fin n → ℝ)
    set a : ℝ := (polarGauge k (y : Fin n → ℝ)).toReal
    have ha : polarGauge k (y : Fin n → ℝ) = (a : EReal) := by
      simpa [a] using
        (EReal.coe_toReal (x := polarGauge k (y : Fin n → ℝ)) htop hbot).symm
    have hale : a ≤ 0 := by
      refine le_of_forall_pos_le_add ?_
      intro ε hε
      have hle := hle_eps ε hε
      have hle' : (a : EReal) ≤ (ε : EReal) := by
        simpa [ha] using hle
      have hle'' : a ≤ ε := (EReal.coe_le_coe_iff).1 hle'
      simpa using hle''
    have hle0 : polarGauge k (y : Fin n → ℝ) ≤ (0 : EReal) := by
      have hle' : (a : EReal) ≤ (0 : EReal) := (EReal.coe_le_coe_iff).2 hale
      simpa [ha] using hle'
    have hle : polarGauge k (y : Fin n → ℝ) ≤ j y := by
      simpa [hy0] using hle0
    exact ⟨hle, htop⟩
  · have hj_bot : j y ≠ (⊥ : EReal) := by
      intro hbot
      have h0le : (0 : EReal) ≤ j y := j_nonneg y
      have h0le' := h0le
      rw [hbot] at h0le'
      have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
      exact (by simp : (0 : EReal) ≠ (⊥ : EReal)) h0eq
    set b : ℝ := (j y).toReal
    have hb : j y = (b : EReal) := by
      simpa [b] using (EReal.coe_toReal (x := j y) (j_ne_top y) hj_bot).symm
    have hb0 : 0 < b := by
      have hb0le : 0 ≤ b := by
        have h0le : (0 : EReal) ≤ j y := j_nonneg y
        have h0le' : (0 : EReal) ≤ (b : EReal) := by simpa [hb] using h0le
        exact (EReal.coe_le_coe_iff).1 h0le'
      have hb0ne : b ≠ 0 := by
        intro hb0
        have : j y = (0 : EReal) := by simp [hb0, hb]
        exact hy0 this
      exact lt_of_le_of_ne hb0le (Ne.symm hb0ne)
    have hposE : (0 : EReal) < j y := by
      simpa [hb] using (EReal.coe_lt_coe_iff.2 hb0)
    have hμmem :
        j y ∈ {μ : EReal |
          0 ≤ μ ∧
            ∀ x : Fin n → ℝ,
              ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ μ * k x} := by
      refine ⟨j_nonneg y, ?_⟩
      intro x
      by_cases hkx_top : k x = ⊤
      · have hmul : j y * k x = ⊤ := by
          simpa [hkx_top] using (EReal.mul_top_of_pos (x := j y) hposE)
        simp [hmul]
      · have hineq :
          ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ k x * j y :=
          innerMulGauge.dotProduct_le_mul_of_ne_top (J := J) (j := j) j_nonneg j_ne_top x hkx_top y
        simpa [mul_comm] using hineq
    have hle : polarGauge k (y : Fin n → ℝ) ≤ j y := by
      exact polarGauge_le_of_feasible hμmem
    have htop : polarGauge k (y : Fin n → ℝ) ≠ ⊤ := by
      intro htop
      have hle' : (⊤ : EReal) ≤ j y := by simpa [htop] using hle
      have htop' : j y = ⊤ := (top_le_iff).1 hle'
      exact (j_ne_top y) htop'
    exact ⟨hle, htop⟩

/-- Given finite nonnegative weights `h` on `H` and `j` on `J` whose products
bound the pairings on `H × J`, the infimum of the feasible nonnegative multipliers
for `j` defines a gauge `k` with closed real-height epigraph. The gauge is finite
and bounded by `h` on `H`, and its polar is finite and bounded by `j` on `J`.
The pairing is bounded by `k x * j y` on the finite domain of `k` and `J`,
and by `k x * polarGauge k y` on the respective finite domains. -/
theorem innerMulGauge.closedGauge_spec {n : ℕ} {H J : Set (Fin n → ℝ)} (h : H → EReal)
    (j : J → EReal)
    (h_nonneg : ∀ x : H, (0 : EReal) ≤ h x)
    (h_ne_top : ∀ x : H, h x ≠ ⊤)
    (j_nonneg : ∀ y : J, (0 : EReal) ≤ j y)
    (j_ne_top : ∀ y : J, j y ≠ ⊤)
    (hineq : ∀ x : H, ∀ y : J, ((x.1 ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ h x * j y) :
    let k : (Fin n → ℝ) → EReal := innerMulGauge (J := J) j
    (IsGauge k ∧ IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k)) ∧
      (∀ x : Fin n → ℝ,
          k x ≠ ⊤ → ∀ y : J, ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ k x * j y) ∧
        (∀ x : H, k x.1 ≠ ⊤) ∧
          (∀ x : H, k x.1 ≤ h x) ∧
            (∀ y : J, polarGauge k (y : Fin n → ℝ) ≠ ⊤) ∧
              (∀ y : J, polarGauge k (y : Fin n → ℝ) ≤ j y) ∧
                (∀ x y : Fin n → ℝ,
                    k x ≠ ⊤ →
                      polarGauge k y ≠ ⊤ → ((x ⬝ᵥ y : ℝ) : EReal) ≤ k x * polarGauge k y) := by
  classical
  dsimp
  set k : (Fin n → ℝ) → EReal := innerMulGauge (J := J) j
  have hk_le_h :
      ∀ x : H, k x.1 ≤ h x ∧ k x.1 ≠ ⊤ := by
    simpa [k] using
      (innerMulGauge.le_on_domain_of_feasible (H := H) (J := J) (h := h) (j := j)
        h_nonneg h_ne_top hineq)
  have hk_ineq :
      ∀ x : Fin n → ℝ, k x ≠ ⊤ → ∀ y : J,
        ((x ⬝ᵥ (y : Fin n → ℝ) : ℝ) : EReal) ≤ k x * j y := by
    intro x hx y
    simpa [k] using
      (innerMulGauge.dotProduct_le_mul_of_ne_top (J := J) (j := j) j_nonneg j_ne_top x hx y)
  have hk : IsGauge k := by
    simpa [k] using innerMulGauge.isGauge (J := J) (j := j)
  have hk_closed :
      IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k) := by
    simpa [k] using
      innerMulGauge.isClosed_epigraph (J := J) (j := j) j_nonneg j_ne_top
  have hpol :
      ∀ y : J, polarGauge k (y : Fin n → ℝ) ≤ j y ∧
        polarGauge k (y : Fin n → ℝ) ≠ ⊤ := by
    simpa [k] using
      innerMulGauge.polar_le_on_domain (J := J) (j := j) j_nonneg j_ne_top
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hk, hk_closed⟩
  · simpa [k] using hk_ineq
  · intro x
    simpa [k] using (hk_le_h x).2
  · intro x
    simpa [k] using (hk_le_h x).1
  · intro y
    exact (hpol y).2
  · intro y
    exact (hpol y).1
  · intro x y hx hy
    exact inner_le_mul_polarGauge (hk := hk) (x := x) (xStar := y) hx hy
