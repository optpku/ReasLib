/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.HomogeneousHull.PositiveScaling
import Mathlib.Analysis.SpecificLimits.Basic
public import ReasLib.Analysis.Convex.Conjugate.AffineMinorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convexity and sublevels of the positively homogeneous hull

For a proper lower semicontinuous convex function on a locally
convex real space, positivity at the origin ensures that the
positively homogeneous hull avoids negative infinity. Subadditivity
then follows from convexity of the original function. If the value
at the origin is also finite, the hull is proper and convex.

In finite dimension, if the original function has negative
infimum, the hull's nonpositive sublevel is contained in the
closure of its strictly negative sublevel.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 14.
-/

public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The positively homogeneous hull of a proper convex lower semicontinuous function on a
locally convex real space avoids bottom if the original function is positive at the origin. -/
theorem ERealFunction.posHomHull_ne_bot
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal} (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f)
    (hf_closed : LowerSemicontinuous f) (hf0 : (0 : EReal) < f 0) :
    ∀ x : E, section14_posHomHull f x ≠ ⊥ := by
  obtain ⟨ψ, hψ⟩ := conjugate_zeroSublevel_nonempty hf hfconv hf_closed hf0
  have hminor : ∀ x : E, (ψ x : EReal) ≤ f x :=
    (fenchelConjugateBilin_le_zero_iff _ f ψ).mp hψ
  have hhull := (linear_le_posHomHull_iff f ψ).mpr hminor
  intro x
  exact ne_of_gt ((EReal.bot_lt_coe (ψ x)).trans_le (hhull x))

/-- The positively homogeneous hull of a Jensen-convex function is subadditive
whenever the hull avoids bottom. -/
theorem ERealFunction.posHomHull_subadd {f : E → EReal} (hf : ERealFunction.IsConvex f)
    (hk_ne_bot : ∀ z : E, section14_posHomHull f z ≠ ⊥) :
    ∀ x y : E, section14_posHomHull f (x + y) ≤
      section14_posHomHull f x + section14_posHomHull f y := by
  intro x y
  let k : E → EReal := section14_posHomHull (E := E) f
  change k (x + y) ≤ k x + k y

  -- Trivial cases where the right-hand side is `⊤`.
  by_cases hkx_top : k x = ⊤
  · have hky_ne_bot : k y ≠ ⊥ := hk_ne_bot y
    have hsum : k x + k y = ⊤ := by simpa [hkx_top] using (EReal.top_add_of_ne_bot hky_ne_bot)
    rw [hsum]
    exact le_top
  by_cases hky_top : k y = ⊤
  · have hkx_ne_bot : k x ≠ ⊥ := hk_ne_bot x
    have hsum : k x + k y = ⊤ := by simpa [hky_top] using (EReal.add_top_of_ne_bot hkx_ne_bot)
    rw [hsum]
    exact le_top

  let a := (k x).toReal
  let b := (k y).toReal
  have ha : k x = (a : EReal) := (EReal.coe_toReal hkx_top (hk_ne_bot x)).symm
  have hb : k y = (b : EReal) := (EReal.coe_toReal hky_top (hk_ne_bot y)).symm

  -- Epsilon argument in `ℝ`.
  have hlt :
      ∀ ε : ℝ, 0 < ε → k (x + y) < ((a + b + ε : ℝ) : EReal) := by
    intro ε hε
    -- Choose a small error term `δ`.
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith

    -- Extract witnesses from the infimum definitions of `k x` and `k y`.
    have hxlt : k x < ((a + δ : ℝ) : EReal) := by
      have : ((a : ℝ) : EReal) < ((a + δ : ℝ) : EReal) := by
        exact_mod_cast (lt_add_of_pos_right a hδ)
      simpa only [ha] using this
    have hylt : k y < ((b + δ : ℝ) : EReal) := by
      have : ((b : ℝ) : EReal) < ((b + δ : ℝ) : EReal) := by
        exact_mod_cast (lt_add_of_pos_right b hδ)
      simpa only [hb] using this

    have hx' :
        ∃ r ∈ {r : EReal | ∃ t : ℝ, 0 < t ∧ r = (t : EReal) * f (t⁻¹ • x)},
          r < ((a + δ : ℝ) : EReal) := sInf_lt_iff.mp hxlt
    have hy' :
        ∃ r ∈ {r : EReal | ∃ t : ℝ, 0 < t ∧ r = (t : EReal) * f (t⁻¹ • y)},
          r < ((b + δ : ℝ) : EReal) := sInf_lt_iff.mp hylt

    rcases hx' with ⟨_, ⟨t1, ht1, rfl⟩, ht1lt⟩
    rcases hy' with ⟨_, ⟨t2, ht2, rfl⟩, ht2lt⟩

    -- Use the scaling `t = t1 + t2` for the sum.
    set t : ℝ := t1 + t2 with ht_def
    have ht : 0 < t := add_pos ht1 ht2
    have ht_ne : t ≠ 0 := ne_of_gt ht

    have hkxy_le :
        k (x + y) ≤ (t : EReal) * f (t⁻¹ • (x + y)) := by
      have hxmem :
          (t : EReal) * f (t⁻¹ • (x + y)) ∈
            {r : EReal | ∃ t' : ℝ, 0 < t' ∧ r = (t' : EReal) * f (t'⁻¹ • (x + y))} := by
        refine ⟨t, ht, rfl⟩
      simpa [k, section14_posHomHull] using (sInf_le hxmem)

    -- Convexity estimate:
    -- `(t1+t2) * f((t1+t2)⁻¹ • (x+y)) ≤ t1 * f(t1⁻¹•x) + t2 * f(t2⁻¹•y)`.
    have hconvineq :
        (t : EReal) * f (t⁻¹ • (x + y)) ≤
          (t1 : EReal) * f (t1⁻¹ • x) + (t2 : EReal) * f (t2⁻¹ • y) := by
      let aCoeff : ℝ := t1 / t
      let bCoeff : ℝ := t2 / t
      have haCoeff : 0 ≤ aCoeff := div_nonneg (le_of_lt ht1) (le_of_lt ht)
      have hbCoeff : 0 ≤ bCoeff := div_nonneg (le_of_lt ht2) (le_of_lt ht)
      have habCoeff : aCoeff + bCoeff = 1 := by
        -- `(t1/t) + (t2/t) = (t1+t2)/t = 1`.
        dsimp [aCoeff, bCoeff]
        field_simp [ht_ne]
        simp [ht_def]
      have harg :
          aCoeff • (t1⁻¹ • x) + bCoeff • (t2⁻¹ • y) = (t⁻¹ : ℝ) • (x + y) := by
        have ht1_ne : t1 ≠ 0 := ne_of_gt ht1
        have ht2_ne : t2 ≠ 0 := ne_of_gt ht2
        calc
          aCoeff • (t1⁻¹ • x) + bCoeff • (t2⁻¹ • y)
              = ((t⁻¹ : ℝ) • x) + ((t⁻¹ : ℝ) • y) := by
                  simp [aCoeff, bCoeff, div_eq_mul_inv, smul_smul, mul_comm, ht1_ne, ht2_ne]
          _ = (t⁻¹ : ℝ) • (x + y) := by
                  simp
      have hweights := (isConvex_iff_two_weights f).mp hf
      have hconv :=
        hweights (x := (t1⁻¹ : ℝ) • x) (y := (t2⁻¹ : ℝ) • y)
          (a := aCoeff) (b := bCoeff) haCoeff hbCoeff habCoeff
      have hconv' :
          f ((t⁻¹ : ℝ) • (x + y)) ≤
            (aCoeff : EReal) * f ((t1⁻¹ : ℝ) • x) + (bCoeff : EReal) * f ((t2⁻¹ : ℝ) • y) := by
        simpa [harg] using hconv
      have htE : (0 : EReal) ≤ (t : EReal) := by
        simpa [EReal.coe_nonneg] using (show (0 : ℝ) ≤ t from le_of_lt ht)
      have hmul := mul_le_mul_of_nonneg_left hconv' htE
      -- Distribute and simplify the coefficients.
      have hta : (t : EReal) * (aCoeff : EReal) = (t1 : EReal) := by
        have hreal : t * aCoeff = t1 := by
          dsimp [aCoeff]
          field_simp [ht_ne]
        calc
          (t : EReal) * (aCoeff : EReal) = ((t * aCoeff : ℝ) : EReal) := by
            simp
          _ = (t1 : EReal) := by simp [hreal]
      have htb : (t : EReal) * (bCoeff : EReal) = (t2 : EReal) := by
        have hreal : t * bCoeff = t2 := by
          dsimp [bCoeff]
          field_simp [ht_ne]
        calc
          (t : EReal) * (bCoeff : EReal) = ((t * bCoeff : ℝ) : EReal) := by
            simp
          _ = (t2 : EReal) := by simp [hreal]
      -- Finish the inequality (distribute and simplify coefficients).
      calc
        (t : EReal) * f ((t⁻¹ : ℝ) • (x + y)) ≤
            (t : EReal) * ((aCoeff : EReal) * f ((t1⁻¹ : ℝ) • x) +
              (bCoeff : EReal) * f ((t2⁻¹ : ℝ) • y)) := hmul
        _ = (t : EReal) * ((aCoeff : EReal) * f ((t1⁻¹ : ℝ) • x)) +
              (t : EReal) * ((bCoeff : EReal) * f ((t2⁻¹ : ℝ) • y) ) := by
            -- Distribute since the multiplier is finite and nonnegative.
            simpa using
              (EReal.left_distrib_of_nonneg_of_ne_top (x := (t : EReal)) htE (by simp)
                ((aCoeff : EReal) * f ((t1⁻¹ : ℝ) • x)) ((bCoeff : EReal) * f ((t2⁻¹ : ℝ) • y)))
        _ =
            ((t : EReal) * (aCoeff : EReal)) * f ((t1⁻¹ : ℝ) • x) +
              ((t : EReal) * (bCoeff : EReal)) * f ((t2⁻¹ : ℝ) • y) := by
            simp [mul_assoc]
        _ = (t1 : EReal) * f ((t1⁻¹ : ℝ) • x) + (t2 : EReal) * f ((t2⁻¹ : ℝ) • y) := by
            simp [hta, htb]

    have hsum_lt :
        (t1 : EReal) * f (t1⁻¹ • x) + (t2 : EReal) * f (t2⁻¹ • y) <
          ((a + δ : ℝ) : EReal) + ((b + δ : ℝ) : EReal) :=
      EReal.add_lt_add ht1lt ht2lt
    have habδ :
        ((a + δ : ℝ) : EReal) + ((b + δ : ℝ) : EReal) = ((a + b + ε : ℝ) : EReal) := by
      calc
        ((a + δ : ℝ) : EReal) + ((b + δ : ℝ) : EReal) =
            ((a + δ + (b + δ) : ℝ) : EReal) := by
              simp
        _ = ((a + b + ε : ℝ) : EReal) := by
              congr 1
              dsimp [δ]
              ring
    have hkxy_lt :
        k (x + y) < ((a + b + ε : ℝ) : EReal) := by
      have hsum_lt' :
          (t1 : EReal) * f (t1⁻¹ • x) + (t2 : EReal) * f (t2⁻¹ • y) <
            ((a + b + ε : ℝ) : EReal) :=
        lt_of_lt_of_le hsum_lt (le_of_eq habδ)
      exact lt_of_le_of_lt (hkxy_le.trans hconvineq) hsum_lt'
    simpa [k] using hkxy_lt

  have hkxy_ltTop : k (x + y) < ⊤ := by
    have : k (x + y) < ((a + b + (1 : ℝ) : ℝ) : EReal) := hlt 1 (by norm_num)
    exact lt_of_lt_of_le this (le_of_lt (EReal.coe_lt_top (a + b + (1 : ℝ))))
  let c := (k (x + y)).toReal
  have hc : k (x + y) = (c : EReal) :=
    (EReal.coe_toReal (ne_of_lt hkxy_ltTop) (hk_ne_bot (x + y))).symm

  have hc_le : c ≤ a + b := by
    refine le_of_forall_pos_lt_add ?_
    intro ε hε
    have hε' : k (x + y) < ((a + b + ε : ℝ) : EReal) := hlt ε hε
    have : ((c : ℝ) : EReal) < ((a + b + ε : ℝ) : EReal) := by simpa [hc] using hε'
    exact (EReal.coe_lt_coe_iff.1 this)

  have hkxy_le : k (x + y) ≤ ((a + b : ℝ) : EReal) := by
    have : ((c : ℝ) : EReal) ≤ ((a + b : ℝ) : EReal) := (EReal.coe_le_coe_iff.2 hc_le)
    simpa [hc] using this

  -- Translate back to `k x + k y`.
  rw [ha, hb, ← EReal.coe_add]
  exact hkxy_le

/-- A proper convex lower semicontinuous function on a locally convex real space has a
proper convex positively homogeneous hull if its value at the origin is finite and positive. -/
theorem ERealFunction.properConvex_posHomHull
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal} (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f)
    (hf_closed : LowerSemicontinuous f) (hf0 : (0 : EReal) < f 0) (hf0_ltTop : f 0 < ⊤) :
    IsProperExtendedRealFunction (section14_posHomHull f) ∧
      ERealFunction.IsConvex (section14_posHomHull f) := by
  let k := section14_posHomHull f
  change IsProperExtendedRealFunction k ∧ ERealFunction.IsConvex k
  have hk_ne_bot : ∀ x : E, k x ≠ ⊥ := posHomHull_ne_bot hf hfconv hf_closed hf0
  have hk0 : k 0 = 0 := posHomHull_zero hf0 hf0_ltTop
  refine ⟨(isProperExtendedRealFunction_iff k).mpr
    ⟨hk_ne_bot, ⟨0, mem_effective_domain.mpr (by rw [hk0]; exact EReal.coe_lt_top 0)⟩⟩,
    (isConvex_iff_two_weights k).mpr ?_⟩
  intro x y a b ha hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)

  have hsub : k (a • x + b • y) ≤ k (a • x) + k (b • y) :=
    posHomHull_subadd hfconv hk_ne_bot (a • x) (b • y)
  have hhom_a : k (a • x) = (a : EReal) * k x := section14_posHomHull_smul f ha_pos x
  have hhom_b : k (b • y) = (b : EReal) * k y := section14_posHomHull_smul f hb_pos y
  simpa only [hhom_a, hhom_b] using hsub

open Filter
open scoped Topology

/-- If the infimum of a proper lower semicontinuous convex function is negative and its
value at zero is positive and finite, the zero sublevel of its positively homogeneous hull
is contained in the closure of the strict zero sublevel. -/
theorem ERealFunction.posHomHull_zeroSublevel_subset_closure_strictSublevel
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal} (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f)
    (hf_closed : LowerSemicontinuous f) (hf0 : (0 : EReal) < f 0) (hf0_ltTop : f 0 < ⊤)
    (hInf : sInf (Set.range f) < (0 : EReal)) :
    {x : E | section14_posHomHull (E := E) f x ≤ (0 : EReal)} ⊆
      closure {x : E | section14_posHomHull (E := E) f x < (0 : EReal)} := by
  classical
  intro x hx
  let k : E → EReal := section14_posHomHull (E := E) f
  -- Pick a direction with `f x0 < 0`.
  have hInf' : (⨅ x, f x) < (0 : EReal) := by simpa only [sInf_range] using hInf
  obtain ⟨x0, hx0⟩ := iInf_lt_iff.mp hInf'
  have hx0k : k x0 < (0 : EReal) :=
    lt_of_le_of_lt (section14_posHomHull_le (E := E) (f := f) x0) hx0

  -- Use a concrete sequence of positive scalars converging to `0`.
  let ε : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hε_pos : ∀ n : ℕ, 0 < ε n := by
    intro n
    have hn : 0 < (n : ℝ) + 1 := by
      have : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
      linarith
    exact one_div_pos.2 hn

  let u : ℕ → E := fun n => x + (ε n) • x0
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 x) := by
    have hsmul : Filter.Tendsto (fun n => (ε n) • x0) Filter.atTop (𝓝 (0 : E)) := by
      simpa using hε_tendsto.smul_const x0
    have : Filter.Tendsto (fun n => x + (ε n) • x0) Filter.atTop (𝓝 (x + 0)) :=
      (tendsto_const_nhds (x := x)).add hsmul
    simpa [u, add_zero] using this

  have hu_mem : ∀ n : ℕ, u n ∈ {z : E | k z < (0 : EReal)} := by
    intro n
    have hsub :=
      ERealFunction.posHomHull_subadd hfconv
        (ERealFunction.posHomHull_ne_bot
          hf
          hfconv hf_closed hf0) x ((ε n) • x0)
    have hkε_le : k ((ε n) • x0) ≤ (ε n : EReal) * f x0 :=
      section14_posHomHull_smul_le (E := E) (f := f) (t := ε n) (hε_pos n) x0
    have hkε_lt0 : (ε n : EReal) * f x0 < (0 : EReal) := by
      -- Multiply the strict inequality `f x0 < 0` by the positive scalar `ε n`.
      have :=
        (OrderIso.strictMono (EReal.mulPosOrderIso (t := ε n) (hε_pos n))) hx0
      simpa using this
    have hkε_lt0' : k ((ε n) • x0) < (0 : EReal) := lt_of_le_of_lt hkε_le hkε_lt0
    have hsum_le : k (x + (ε n) • x0) ≤ k x + k ((ε n) • x0) := by
      simpa [k] using hsub
    have hx' : k x ≤ (0 : EReal) := by simpa [k] using hx
    have hsum_le' : k (x + (ε n) • x0) ≤ (0 : EReal) + k ((ε n) • x0) := by
      exact le_trans hsum_le (add_le_add_left hx' _)
    have hsum_lt : k (x + (ε n) • x0) < (0 : EReal) := by
      -- `0 + k((ε n)•x0) = k((ε n)•x0)` and the latter is `< 0`.
      have : k (x + (ε n) • x0) ≤ k ((ε n) • x0) := by simpa using hsum_le'
      exact lt_of_le_of_lt this (by simpa using hkε_lt0')
    simpa [u] using hsum_lt

  -- Conclude by "closure from convergence": `u n → x` and `u n ∈ {k < 0}`.
  refine mem_closure_of_tendsto hu_tendsto ?_
  refine Filter.mem_of_superset Filter.univ_mem ?_
  intro n hn
  exact hu_mem n
