/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Gauge.Like
public import ReasLib.Analysis.Convex.Gauge.Composition
public import ReasLib.Analysis.Convex.Conjugate.MonotonePower
import ReasLib.Data.EReal.PositiveScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Powers of closed gauges and their conjugates

A closed proper convex function positively homogeneous of degree `p > 1`
is a normalized power `k^p / p` of a closed gauge `k`. Its Fenchel conjugate
is `(k°)^q / q`, where `k°` is the polar gauge and `1 / p + 1 / q = 1`.
The module proves the converse homogeneity statement and recovers the two
gauges by taking the corresponding extended-real roots.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Matrix Pointwise

/-- A closed proper convex function that is positively homogeneous of degree `p > 1`
is `(1/p) * phiPow p ∘ k` for a closed gauge `k`. The gauge is the support function
of the polar of the `1/p` sublevel. -/
theorem exists_closedGauge_power_of_posHomogeneous {n : ℕ} {p : ℝ}
    {f : (Fin n → ℝ) → EReal} (hp : 1 < p)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hf_hom : PositivelyHomogeneousOfDegree (n := n) p f) :
    ∃ k : (Fin n → ℝ) → EReal, IsClosedGauge k ∧
      f = fun x => ((1 / p : ℝ) : EReal) * phiPow p (k x) := by
  classical
  have hf_gl : IsGaugeLike f :=
    isGaugeLike_of_closedProperConvex_posHomogeneous hp hf_closed hf_proper hf_hom
  have hf_glc : IsGaugeLikeClosedProperConvex f := ⟨hf_gl, hf_closed, hf_proper⟩
  have hf0 : f 0 = 0 :=
    zero_value_of_closedProperConvex_posHomogeneous hp hf_closed hf_proper hf_hom
  have hβpos : 0 < (1 / p : ℝ) := by
    have : 0 < p := by linarith
    exact one_div_pos.mpr this
  have hβ0 : f 0 < ((1 / p : ℝ) : EReal) := by
    have h0 : (0 : EReal) < ((1 / p : ℝ) : EReal) := by exact_mod_cast hβpos
    calc
      f 0 = (0 : EReal) := hf0
      _ < ((1 / p : ℝ) : EReal) := h0
  set k : (Fin n → ℝ) → EReal :=
    SupportFunction.coordinate
      {xStar | ∀ x ∈ {x | f x ≤ ((1 / p : ℝ) : EReal)}, (x ⬝ᵥ xStar : ℝ) ≤ 1}
  have hk' :
      IsClosedGauge k ∧ {x | k x ≤ (1 : EReal)} = {x | f x ≤ ((1 / p : ℝ) : EReal)} := by
    exact hf_glc.closedGauge_of_sublevel_polar hβ0
  have hk : IsClosedGauge k := hk'.1
  have hunit : {x | k x ≤ (1 : EReal)} = {x | f x ≤ ((1 / p : ℝ) : EReal)} := hk'.2
  have hk_gauge : IsGauge k := hk.1
  have hsub :
      ∀ {r : ℝ}, 0 < r →
        {x | k x ≤ (r : EReal)} =
          {x | f x ≤ (((1 / p : ℝ) * Real.rpow r p) : ℝ)} :=
    sublevel_closedGauge_eq_sublevel_f_pow (hp := by linarith) (hf_hom := hf_hom) (hk := hk_gauge)
      hunit
  have hnonneg : ∀ x : Fin n → ℝ, (0 : EReal) ≤ f x :=
    hf_gl.nonneg_of_zero hf0
  refine ⟨k, hk, ?_⟩
  funext x
  by_cases hkx_top : k x = ⊤
  ·
    have hfx_top : f x = ⊤ := by
      by_contra hfx_top
      have hfx_bot : f x ≠ ⊥ := hf_proper.2.2 x (by simp)
      set M : ℝ := (f x).toReal
      have hM_coe : (M : EReal) = f x := EReal.coe_toReal (x := f x) hfx_top hfx_bot
      have hM_nonneg : 0 ≤ M := by
        have : (0 : EReal) ≤ (M : EReal) := by simpa [hM_coe] using hnonneg x
        exact (EReal.coe_le_coe_iff).1 this
      have hM1_pos : 0 < M + 1 := by linarith
      set β : ℝ := 1 / p
      have hβpos' : 0 < β := by
        have : 0 < p := by linarith
        exact one_div_pos.mpr this
      set t : ℝ := Real.rpow (β / (M + 1)) (1 / p)
      have htpos : 0 < t := by
        have hbase : 0 < β / (M + 1) := by exact div_pos hβpos' hM1_pos
        exact Real.rpow_pos_of_pos hbase (1 / p)
      have htpow : Real.rpow t p = β / (M + 1) := by
        have hbase_nonneg : 0 ≤ β / (M + 1) := by
          exact le_of_lt (div_pos hβpos' hM1_pos)
        have hpne : p ≠ 0 := by linarith
        simpa [t, one_div] using (Real.rpow_inv_rpow (x := β / (M + 1)) hbase_nonneg hpne)
      have hmul_le : Real.rpow t p * M ≤ β := by
        have hmul : Real.rpow t p * M = β * (M / (M + 1)) := by
          calc
            Real.rpow t p * M = (β / (M + 1)) * M := by rw [htpow]
            _ = β * (M / (M + 1)) := by
              simp [div_eq_mul_inv, mul_comm, mul_left_comm]
        have hfrac_le : M / (M + 1) ≤ 1 := by
          have hle : M ≤ M + 1 := by linarith
          exact (div_le_one hM1_pos).2 hle
        have hβnonneg : 0 ≤ β := le_of_lt hβpos'
        calc
          Real.rpow t p * M = β * (M / (M + 1)) := hmul
          _ ≤ β * 1 := by exact mul_le_mul_of_nonneg_left hfrac_le hβnonneg
          _ = β := by ring
      have hle_real : ((Real.rpow t p * M : ℝ) : EReal) ≤ (β : EReal) := by
        exact_mod_cast hmul_le
      have hle' : ((Real.rpow t p : ℝ) : EReal) * f x ≤ (β : EReal) := by
        calc
          ((Real.rpow t p : ℝ) : EReal) * f x =
              ((Real.rpow t p : ℝ) : EReal) * (M : EReal) := by simp [hM_coe]
          _ = ((Real.rpow t p * M : ℝ) : EReal) := by simp [EReal.coe_mul]
          _ ≤ (β : EReal) := hle_real
      have hhom : f (t • x) = ((Real.rpow t p : ℝ) : EReal) * f x := hf_hom x t htpos
      have hle : f (t • x) ≤ (β : EReal) := by simpa [hhom] using hle'
      have hx_mem : t • x ∈ {x | f x ≤ (β : EReal)} := by simpa using hle
      have hx_mem' : t • x ∈ {x | k x ≤ (1 : EReal)} := by simpa [hunit] using hx_mem
      have hk_le : k (t • x) ≤ (1 : EReal) := by simpa using hx_mem'
      have hk_scale : k (t • x) = ((t : ℝ) : EReal) * k x :=
        hk_gauge.2.2.1 x t (le_of_lt htpos)
      have hk_top' : k (t • x) = ⊤ := by
        simp [hk_scale, hkx_top, EReal.coe_mul_top_of_pos htpos]
      have : (⊤ : EReal) ≤ (1 : EReal) := by simpa [hk_top'] using hk_le
      exact (not_top_le_coe 1) this
    have hmul_top : ((p⁻¹ : ℝ) : EReal) * (⊤ : EReal) = (⊤ : EReal) := by
      simpa [one_div] using (EReal.coe_mul_top_of_pos (one_div_pos.mpr (by linarith)))
    simp [phiPow, hkx_top, hfx_top, hmul_top, one_div]
  ·
    have hkx_ne_bot : k x ≠ ⊥ := IsGauge.ne_bot hk_gauge x
    set r : ℝ := (k x).toReal
    have hr_coe : (r : EReal) = k x := EReal.coe_toReal (x := k x) hkx_top hkx_ne_bot
    have hr_nonneg : 0 ≤ r := by
      have : (0 : EReal) ≤ (r : EReal) := by simpa [hr_coe.symm] using hk_gauge.2.1 x
      exact (EReal.coe_le_coe_iff).1 this
    by_cases hr0 : r = 0
    ·
      have hkx_zero : k x = (0 : EReal) := by simpa [hr0] using hr_coe.symm
      have hx_mem : x ∈ {x | k x ≤ (1 : EReal)} := by
        simp [hkx_zero]
      have hfx_le : f x ≤ ((1 / p : ℝ) : EReal) := by
        have hx_mem' : x ∈ {x | f x ≤ ((1 / p : ℝ) : EReal)} := by
          simpa [hunit] using hx_mem
        simpa using hx_mem'
      have hfx_top : f x ≠ ⊤ := by
        intro htop
        rw [htop] at hfx_le
        exact (not_top_le_coe (1 / p : ℝ)) hfx_le
      have hfx_bot : f x ≠ ⊥ := hf_proper.2.2 x (by simp)
      by_cases hfx_zero : f x = 0
      ·
        have hpne : p ≠ 0 := by linarith
        have hphi : phiPow p (k x) = (0 : EReal) := by
          simp [phiPow, hkx_zero, Real.zero_rpow hpne]
        simp [hfx_zero, hphi]
      ·
        have hfx_pos : (0 : EReal) < f x :=
          lt_of_le_of_ne (hnonneg x) (by symm; exact hfx_zero)
        set M : ℝ := (f x).toReal
        have hM_coe : (M : EReal) = f x := EReal.coe_toReal (x := f x) hfx_top hfx_bot
        have hM_pos : 0 < M := by
          have : (0 : EReal) < (M : EReal) := by simpa [hM_coe] using hfx_pos
          exact (EReal.coe_lt_coe_iff).1 this
        set β : ℝ := 1 / p
        have hβpos' : 0 < β := by
          have : 0 < p := by linarith
          exact one_div_pos.mpr this
        set t : ℝ := Real.rpow (β / M + 1) (1 / p)
        have htpos : 0 < t := by
          have hdiv : 0 < β / M := div_pos hβpos' hM_pos
          have hbase : 0 < β / M + 1 := by linarith [hdiv]
          exact Real.rpow_pos_of_pos hbase (1 / p)
        have htpow : Real.rpow t p = β / M + 1 := by
          have hbase_nonneg : 0 ≤ β / M + 1 := by
            have hdiv : 0 < β / M := div_pos hβpos' hM_pos
            linarith [hdiv]
          have hpne : p ≠ 0 := by linarith
          simpa [t, one_div] using (Real.rpow_inv_rpow (x := β / M + 1) hbase_nonneg hpne)
        have hmul_gt : Real.rpow t p * M > β := by
          have hmul : Real.rpow t p * M = β + M := by
            calc
              Real.rpow t p * M = (β / M + 1) * M := by rw [htpow]
              _ = β + M := by field_simp [hM_pos.ne']
          have hβlt : β < β + M := by linarith [hM_pos]
          calc
            β < β + M := hβlt
            _ = Real.rpow t p * M := by
              symm
              exact hmul
        have hle_real : ((β : ℝ) : EReal) < ((Real.rpow t p * M : ℝ) : EReal) := by
          exact_mod_cast hmul_gt
        have hle' : (β : EReal) < ((Real.rpow t p : ℝ) : EReal) * f x := by
          calc
            (β : EReal) < ((Real.rpow t p * M : ℝ) : EReal) := hle_real
            _ = ((Real.rpow t p : ℝ) : EReal) * (M : EReal) := by
              simp [EReal.coe_mul]
            _ = ((Real.rpow t p : ℝ) : EReal) * f x := by simp [hM_coe]
        have hhom : f (t • x) = ((Real.rpow t p : ℝ) : EReal) * f x := hf_hom x t htpos
        have hgt : (β : EReal) < f (t • x) := by simpa [hhom] using hle'
        have hk_scale : k (t • x) = ((t : ℝ) : EReal) * k x :=
          hk_gauge.2.2.1 x t (le_of_lt htpos)
        have hk_zero : k (t • x) = (0 : EReal) := by
          simp [hk_scale, hkx_zero]
        have hx_mem : t • x ∈ {x | k x ≤ (1 : EReal)} := by
          simp [hk_zero]
        have hx_mem' : t • x ∈ {x | f x ≤ (β : EReal)} := by
          simpa [hunit, β] using hx_mem
        have hle : f (t • x) ≤ (β : EReal) := by simpa using hx_mem'
        exact (not_lt_of_ge hle hgt).elim
    ·
      have hrpos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have hx_mem : x ∈ {x | k x ≤ (r : EReal)} := by
        have : k x ≤ (r : EReal) := by simp [hr_coe]
        simpa using this
      have hfx_le : f x ≤ (((1 / p : ℝ) * Real.rpow r p) : EReal) := by
        have hx_mem' : x ∈ {x | f x ≤ (((1 / p : ℝ) * Real.rpow r p) : EReal)} := by
          simpa [hsub hrpos] using hx_mem
        simpa using hx_mem'
      set y : Fin n → ℝ := (r⁻¹) • x
      have hk_scale : k y = ((r⁻¹ : ℝ) : EReal) * k x :=
        hk_gauge.2.2.1 x r⁻¹ (le_of_lt (inv_pos.mpr hrpos))
      have hk_y : k y = (1 : EReal) := by
        have hrne : r ≠ 0 := ne_of_gt hrpos
        calc
          k y = ((r⁻¹ : ℝ) : EReal) * (r : EReal) := by
            simp [y, hr_coe.symm, hk_scale]
          _ = ((r⁻¹ * r : ℝ) : EReal) := by simp [EReal.coe_mul]
          _ = (1 : EReal) := by
            have : (r⁻¹ * r : ℝ) = 1 := by field_simp [hrne]
            simp [this]
      have hy_mem : y ∈ {x | k x ≤ (1 : EReal)} := by
        simp [hk_y]
      have hfy_le : f y ≤ ((1 / p : ℝ) : EReal) := by
        have hy_mem' : y ∈ {x | f x ≤ ((1 / p : ℝ) : EReal)} := by
          simpa [hunit] using hy_mem
        simpa using hy_mem'
      have hfy_ge : ((1 / p : ℝ) : EReal) ≤ f y := by
        by_contra hlt
        have hlt' : f y < ((1 / p : ℝ) : EReal) := lt_of_not_ge hlt
        by_cases hfy_zero : f y = 0
        ·
          set s0 : ℝ := (1 / 2 : ℝ)
          have hs0_pos : 0 < s0 := by norm_num
          have hle_real : (0 : ℝ) ≤ (1 / p : ℝ) * Real.rpow s0 p := by
            have hβpos'' : 0 < (1 / p : ℝ) := by
              have : 0 < p := by linarith
              exact one_div_pos.mpr this
            have hβnonneg : 0 ≤ (1 / p : ℝ) := le_of_lt hβpos''
            have hs0_nonneg : 0 ≤ s0 := by linarith
            have hpow_nonneg : 0 ≤ Real.rpow s0 p := by
              simpa using (Real.rpow_nonneg hs0_nonneg p)
            exact mul_nonneg hβnonneg hpow_nonneg
          have hy_mem' : y ∈ {x | f x ≤ (((1 / p : ℝ) * Real.rpow s0 p) : EReal)} := by
            have : f y ≤ (((1 / p : ℝ) * Real.rpow s0 p) : EReal) := by
              have hle' : (0 : EReal) ≤ (((1 / p : ℝ) * Real.rpow s0 p) : EReal) := by
                exact_mod_cast hle_real
              simpa [hfy_zero] using hle'
            simpa using this
          have hk_le : k y ≤ (s0 : EReal) := by
            have hy_mem'' : y ∈ {x | k x ≤ (s0 : EReal)} := by
              simpa [hsub hs0_pos] using hy_mem'
            simpa using hy_mem''
          have : (1 : EReal) ≤ (s0 : EReal) := by
            simpa [hk_y] using hk_le
          have : (1 : ℝ) ≤ s0 := by exact_mod_cast this
          have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by simpa [s0] using this
          nlinarith
        ·
          have hfy_bot : f y ≠ ⊥ := hf_proper.2.2 y (by simp [y])
          have hfy_top : f y ≠ ⊤ := by
            intro htop
            rw [htop] at hfy_le
            exact (not_top_le_coe (1 / p : ℝ)) hfy_le
          set Fy : ℝ := (f y).toReal
          have hFy_coe : (Fy : EReal) = f y := EReal.coe_toReal (x := f y) hfy_top hfy_bot
          have hFy_pos : 0 < Fy := by
            have hfy_pos : (0 : EReal) < f y :=
              lt_of_le_of_ne (hnonneg y) (by symm; exact hfy_zero)
            have : (0 : EReal) < (Fy : EReal) := by simpa [hFy_coe] using hfy_pos
            exact (EReal.coe_lt_coe_iff).1 this
          have hFy_nonneg : 0 ≤ Fy := le_of_lt hFy_pos
          have hFy_lt : Fy < (1 / p : ℝ) := by
            have : (Fy : EReal) < ((1 / p : ℝ) : EReal) := by simpa [hFy_coe] using hlt'
            exact (EReal.coe_lt_coe_iff).1 this
          set s : ℝ := Real.rpow (Fy / (1 / p : ℝ)) (1 / p)
          have hs_pos : 0 < s := by
            have hbase : 0 < Fy / (1 / p : ℝ) := by
              have hβpos'' : 0 < (1 / p : ℝ) := by
                have : 0 < p := by linarith
                exact one_div_pos.mpr this
              exact div_pos hFy_pos hβpos''
            exact Real.rpow_pos_of_pos hbase (1 / p)
          have hs_lt_one : s < 1 := by
            have hbase_nonneg : 0 ≤ Fy / (1 / p : ℝ) := by
              have hβpos'' : 0 < (1 / p : ℝ) := by
                have : 0 < p := by linarith
                exact one_div_pos.mpr this
              exact div_nonneg hFy_nonneg (le_of_lt hβpos'')
            have hbase_lt_one : Fy / (1 / p : ℝ) < 1 := by
              have hβpos'' : 0 < (1 / p : ℝ) := by
                have : 0 < p := by linarith
                exact one_div_pos.mpr this
              exact (div_lt_one hβpos'').2 hFy_lt
            have hpow_pos : 0 < (1 / p : ℝ) := by
              have : 0 < p := by linarith
              exact one_div_pos.mpr this
            simpa [s] using (Real.rpow_lt_one hbase_nonneg hbase_lt_one hpow_pos)
          have hspow : Real.rpow s p = Fy / (1 / p : ℝ) := by
            have hbase_nonneg : 0 ≤ Fy / (1 / p : ℝ) := by
              have hβpos'' : 0 < (1 / p : ℝ) := by
                have : 0 < p := by linarith
                exact one_div_pos.mpr this
              exact div_nonneg hFy_nonneg (le_of_lt hβpos'')
            have hpne : p ≠ 0 := by linarith
            simpa [s, one_div] using (Real.rpow_inv_rpow (x := Fy / (1 / p : ℝ)) hbase_nonneg hpne)
          have hy_mem' : y ∈ {x | f x ≤ (((1 / p : ℝ) * Real.rpow s p) : EReal)} := by
            have hle_real : ((Fy : ℝ) : EReal) ≤
                (((1 / p : ℝ) * Real.rpow s p) : EReal) := by
              have hle_real' : Fy ≤ (1 / p : ℝ) * Real.rpow s p := by
                have hpne : p ≠ 0 := by linarith
                have hcalc : (1 / p : ℝ) * Real.rpow s p = Fy := by
                  calc
                    (1 / p : ℝ) * Real.rpow s p =
                        (1 / p : ℝ) * (Fy / (1 / p : ℝ)) := by rw [hspow]
                    _ = Fy := by field_simp [hpne]
                exact le_of_eq hcalc.symm
              exact_mod_cast hle_real'
            simpa [hFy_coe] using hle_real
          have hk_le : k y ≤ (s : EReal) := by
            have hy_mem'' : y ∈ {x | k x ≤ (s : EReal)} := by
              have hs_pos' : 0 < s := hs_pos
              simpa [hsub hs_pos'] using hy_mem'
            simpa using hy_mem''
          have : (1 : EReal) ≤ (s : EReal) := by
            simpa [hk_y] using hk_le
          have : (1 : ℝ) ≤ s := by exact_mod_cast this
          exact (not_lt_of_ge this hs_lt_one).elim
      have hfy_eq : f y = ((1 / p : ℝ) : EReal) := le_antisymm hfy_le hfy_ge
      have hhom : f x = ((Real.rpow r p : ℝ) : EReal) * f y := by
        have hx_eq : r • y = x := by
          have hrne : r ≠ 0 := ne_of_gt hrpos
          simp [y, smul_smul, hrne]
        simpa [hx_eq] using (hf_hom y r hrpos)
      have hphi : phiPow p (k x) = ((Real.rpow r p : ℝ) : EReal) := by
        simp [phiPow, hr_coe.symm, max_eq_left hr_nonneg]
      calc
        f x = ((Real.rpow r p : ℝ) : EReal) * f y := hhom
        _ = ((1 / p : ℝ) : EReal) * ((Real.rpow r p : ℝ) : EReal) := by
          simp [hfy_eq, mul_comm]
        _ = ((1 / p : ℝ) : EReal) * phiPow p (k x) := by simp [hphi]

/-- If a profile `φ` scales with degree `p` on nonnegative inputs under positive real
scalars, then its normalized composition `(1/p) * φ ∘ k` with a closed gauge `k`
is positively homogeneous of degree `p`. -/
theorem posHomogeneous_of_closedGauge_profile {n : ℕ} {p : ℝ}
    {f : (Fin n → ℝ) → EReal} {φ : EReal → EReal}
    (hφ : ∀ {z : EReal} {t : ℝ}, 0 ≤ z → 0 < t →
      φ (((t : ℝ) : EReal) * z) = ((Real.rpow t p : ℝ) : EReal) * φ z) :
    (∃ k : (Fin n → ℝ) → EReal, IsClosedGauge k ∧
        f = fun x => ((1 / p : ℝ) : EReal) * φ (k x)) →
      PositivelyHomogeneousOfDegree (n := n) p f := by
  intro h
  rcases h with ⟨k, hk, rfl⟩
  intro x t ht
  have hk_scale : k (t • x) = ((t : ℝ) : EReal) * k x :=
    hk.1.2.2.1 x t (le_of_lt ht)
  have hk_nonneg : (0 : EReal) ≤ k x := hk.1.2.1 x
  calc
    ((1 / p : ℝ) : EReal) * φ (k (t • x)) =
        ((1 / p : ℝ) : EReal) * φ (((t : ℝ) : EReal) * k x) := by
      simp [hk_scale]
    _ = ((1 / p : ℝ) : EReal) * (((Real.rpow t p : ℝ) : EReal) * φ (k x)) := by
      simp [hφ hk_nonneg ht]
    _ = ((Real.rpow t p : ℝ) : EReal) * (((1 / p : ℝ) : EReal) * φ (k x)) := by
      simp [mul_assoc, mul_left_comm, mul_comm]

/-- If `p > 1` and `1/p + 1/q = 1`, the Fenchel conjugate of `(1/p) * phiPow p ∘ k`
for a closed gauge `k` is `(1/q) * phiPow q ∘ polarGauge k` and is positively
homogeneous of degree `q`. -/
theorem fenchelConjugate_closedGauge_power {n : ℕ} {p q : ℝ}
    (hp : 1 < p) (hpq : (1 / p) + (1 / q) = 1) {f : (Fin n → ℝ) → EReal}
    {k : (Fin n → ℝ) → EReal} (hk : IsClosedGauge k)
    (hfk : f = fun x => ((1 / p : ℝ) : EReal) * phiPow p (k x)) :
    PositivelyHomogeneousOfDegree (n := n) q (ERealConvex.fenchelConjugate f) ∧
      ∀ xStar : Fin n → ℝ,
        ERealConvex.fenchelConjugate f xStar = ((1 / q : ℝ) : EReal) * phiPow q (polarGauge k xStar) := by
  classical
  set gPow : EReal → EReal := fun z => ((1 / p : ℝ) : EReal) * phiPow p z
  have hbasic := gPow_basic (p := p) hp
  have hg_mono : Monotone gPow := hbasic.1
  have hg_top : gPow ⊤ = ⊤ := hbasic.2.1
  have hζ :
      ∃ ζ : ℝ, 0 < ζ ∧ gPow (ζ : EReal) ≠ ⊤ ∧ gPow (ζ : EReal) ≠ ⊥ := hbasic.2.2
  have hfg' : f = fun x => gPow (k x) := by
    simpa [gPow] using hfk
  have hformula :
      ∀ xStar : Fin n → ℝ,
        ERealConvex.fenchelConjugate f xStar = monotoneConjugateERealNonneg gPow (polarGauge k xStar) :=
    (fenchelConjugate_eq_monotoneConjugate_polarGauge_of_comp (n := n) (f := f) (k := k)
          (g := gPow) hk hfg' hg_mono hg_top hζ).2
  have hformula' :
      ∀ xStar : Fin n → ℝ,
        ERealConvex.fenchelConjugate f xStar = ((1 / q : ℝ) : EReal) * phiPow q (polarGauge k xStar) := by
    intro xStar
    have hpol_nonneg : (0 : EReal) ≤ polarGauge k xStar := (polarGauge_isGauge (k := k)).2.1 xStar
    calc
      ERealConvex.fenchelConjugate f xStar =
          monotoneConjugateERealNonneg gPow (polarGauge k xStar) := hformula xStar
      _ = ((1 / q : ℝ) : EReal) * phiPow q (polarGauge k xStar) := by
          simpa [gPow] using
            (monotoneConjugateERealNonneg_gPow_eq_one_div_q_phiPow (p := p) (q := q) hp hpq
              hpol_nonneg)
  have hpos : PositivelyHomogeneousOfDegree (n := n) q (ERealConvex.fenchelConjugate f) := by
    intro x t ht
    have hkStar : IsGauge (polarGauge k) := polarGauge_isGauge (k := k)
    have hkStar_nonneg : (0 : EReal) ≤ polarGauge k x := hkStar.2.1 x
    have hkStar_scale :
        polarGauge k (t • x) = ((t : ℝ) : EReal) * polarGauge k x :=
      hkStar.2.2.1 x t (le_of_lt ht)
    calc
      ERealConvex.fenchelConjugate f (t • x) =
          ((1 / q : ℝ) : EReal) * phiPow q (polarGauge k (t • x)) := hformula' (t • x)
      _ = ((1 / q : ℝ) : EReal) * phiPow q (((t : ℝ) : EReal) * polarGauge k x) := by
          simp [hkStar_scale]
      _ = ((1 / q : ℝ) : EReal) *
            (((Real.rpow t q : ℝ) : EReal) * phiPow q (polarGauge k x)) := by
          simp [phiPow_mul_of_nonneg (r := q) (z := polarGauge k x) (t := t) hkStar_nonneg ht]
      _ = ((Real.rpow t q : ℝ) : EReal) *
            (((1 / q : ℝ) : EReal) * phiPow q (polarGauge k x)) := by
          simp [mul_assoc, mul_left_comm, mul_comm]
      _ = ((Real.rpow t q : ℝ) : EReal) * ERealConvex.fenchelConjugate f x := by
          simp [hformula']
  exact ⟨hpos, hformula'⟩

/-- If `p > 1` and `1 / p + 1 / q = 1`, and `f` and its Fenchel conjugate are the
normalized powers of a closed gauge and its polar, respectively, then the gauges are
recovered as `(p f)^{1/p}` and `(q f^*)^{1/q}` in extended-real arithmetic. -/
theorem IsClosedGauge.recover_from_power {n : ℕ} {p q : ℝ} (hp : 1 < p)
    (hpq : (1 / p) + (1 / q) = 1) {f : (Fin n → ℝ) → EReal}
    {k0 : (Fin n → ℝ) → EReal} (hk0 : IsClosedGauge k0)
    (hfk0 : f = fun x => ((1 / p : ℝ) : EReal) * phiPow p (k0 x))
    (hfc : ∀ xStar : Fin n → ℝ,
      ERealConvex.fenchelConjugate f xStar =
        ((1 / q : ℝ) : EReal) * phiPow q (polarGauge k0 xStar)) :
    (fun x => phiPow (1 / p) (((p : ℝ) : EReal) * f x)) = k0 ∧
      (fun xStar =>
        phiPow (1 / q) (((q : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar)) =
        polarGauge k0 := by
  have hp_pos : 0 < p := by linarith
  have hp_inv_lt : (1 / p : ℝ) < 1 := by
    simpa using (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hp)
  have hq_pos : 0 < q := one_div_pos.mp (by linarith : 0 < (1 / q : ℝ))
  constructor
  · funext x
    calc
      phiPow (1 / p) ((p : EReal) * f x) = phiPow (1 / p) (phiPow p (k0 x)) := by
        simp only [hfk0, one_div, EReal.coe_mul_coe_inv_mul_cancel_of_pos hp_pos]
      _ = k0 x := phiPow_inv_phiPow hp_pos (hk0.1.2.1 x)
  · funext xStar
    calc
      phiPow (1 / q) ((q : EReal) * ERealConvex.fenchelConjugate f xStar) =
          phiPow (1 / q) (phiPow q (polarGauge k0 xStar)) := by
        simp only [hfc, one_div, EReal.coe_mul_coe_inv_mul_cancel_of_pos hq_pos]
      _ = polarGauge k0 xStar := phiPow_inv_phiPow hq_pos (polarGauge_nonneg xStar)

/-- For `p > 1` and `1 / p + 1 / q = 1`, a closed proper convex function `f`
that is positively homogeneous of degree `p` yields the closed gauge `(p f)^(1/p)`.
Its polar is `(q f*)^(1/q)`, where `f*` is the Fenchel conjugate and both
powers are taken in extended-real arithmetic. -/
theorem closedGauge_power_and_polar {n : ℕ} {p q : ℝ}
    (hp : 1 < p) (hpq : (1 / p) + (1 / q) = 1) {f : (Fin n → ℝ) → EReal}
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hf_hom : PositivelyHomogeneousOfDegree (n := n) p f) :
    let k : (Fin n → ℝ) → EReal := fun x => phiPow (1 / p) (((p : ℝ) : EReal) * f x)
    let kStar : (Fin n → ℝ) → EReal :=
      fun xStar => phiPow (1 / q) (((q : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar)
    IsClosedGauge k ∧ polarGauge k = kStar := by
  obtain ⟨k, hk, hfk⟩ := exists_closedGauge_power_of_posHomogeneous hp hf_closed hf_proper hf_hom
  have hconj := (fenchelConjugate_closedGauge_power hp hpq hk hfk).2
  obtain ⟨hroot, hpolar⟩ := hk.recover_from_power hp hpq hfk hconj
  dsimp only
  rw [hroot, hpolar]
  exact ⟨hk, rfl⟩

/-- For `p > 1` and `1/p + 1/q = 1`, a closed proper convex function is positively
homogeneous of degree `p` exactly when it is the normalized `p`-th power of a closed
gauge. For every such gauge, the Fenchel conjugate is the normalized `q`-th power of
the polar gauge and is positively homogeneous of degree `q`. -/
theorem closedGauge_power_representation_and_conjugate {n : ℕ}
    {p q : ℝ} (hp : 1 < p) (hpq : (1 / p) + (1 / q) = 1) {f : (Fin n → ℝ) → EReal}
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    (PositivelyHomogeneousOfDegree (n := n) p f ↔
        ∃ k : (Fin n → ℝ) → EReal, IsClosedGauge k ∧
          f = fun x => ((1 / p : ℝ) : EReal) * phiPow p (k x)) ∧
      (∀ k : (Fin n → ℝ) → EReal,
        IsClosedGauge k →
          f = (fun x => ((1 / p : ℝ) : EReal) * phiPow p (k x)) →
            PositivelyHomogeneousOfDegree (n := n) q (ERealConvex.fenchelConjugate f) ∧
              ∀ xStar : Fin n → ℝ,
                ERealConvex.fenchelConjugate f xStar = ((1 / q : ℝ) : EReal) * phiPow q (polarGauge k xStar)) := by
  constructor
  · constructor
    · exact exists_closedGauge_power_of_posHomogeneous hp hf_closed hf_proper
    · apply posHomogeneous_of_closedGauge_profile (φ := phiPow p)
      intro z t hz ht
      exact phiPow_mul_of_nonneg hz ht
  · intro k hk hfk
    exact fenchelConjugate_closedGauge_power hp hpq hk hfk
