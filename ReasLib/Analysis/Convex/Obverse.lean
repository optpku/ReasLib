/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Data.EReal.PositiveScaling
public import ReasLib.Data.EReal.RealBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The obverse of a convex function

The obverse `obverseConvex f` at `x` is the extended-real infimum of the
positive scales at which the perspective at `x` is at most one.

For a nonnegative closed convex function vanishing at the origin, the obverse
sublevel at a positive scale is exactly the unit sublevel of the corresponding
perspective slice. Equivalently, it is the dilation of the reciprocal
sublevel of the original function. A further equivalence exchanges the
positive scale and bound between a dilation of the function and a dilation
of its obverse.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped Pointwise Topology

/-- The obverse at `x` is the extended-real infimum of the positive scales `t`
at which the perspective value `t * f (t⁻¹ • x)` is at most one. An empty set
of feasible scales gives value `⊤`. -/
@[expose] noncomputable def obverseConvex {n : ℕ} (f : (Fin n → ℝ) → EReal) : (Fin n → ℝ) → EReal :=
  fun x =>
    sInf
      {μ : EReal |
        ∃ t : ℝ,
          0 < t ∧
            μ = (t : EReal) ∧
              (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal)}

/-- The obverse `sInf` set is the image of its positive real parameters. -/
private lemma obverseConvex_set_eq_image_pos {n : ℕ} (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    {μ : EReal |
        ∃ t : ℝ,
          0 < t ∧ μ = (t : EReal) ∧
            (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal)} =
      (fun t : ℝ => (t : EReal)) ''
        {t : ℝ | 0 < t ∧ (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal)} := by
  ext μ
  constructor
  · rintro ⟨t, ht, rfl, hle⟩
    exact ⟨t, ⟨ht, hle⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hle⟩, rfl⟩
    exact ⟨t, ht, rfl, hle⟩

/-- Feasibility at a positive scalar gives an upper bound for the obverse. -/
lemma obverseConvex_le_coe_pos_of_perspective_le_one {n : ℕ} (f : (Fin n → ℝ) → EReal)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ)
    (hle : (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal)) :
    obverseConvex f x ≤ (t : EReal) := by
  unfold obverseConvex
  refine sInf_le ?_
  exact ⟨t, ht, rfl, hle⟩

/-- The obverse is always nonnegative. -/
lemma obverseConvex_nonneg {n : ℕ} (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    (0 : EReal) ≤ obverseConvex f x := by
  unfold obverseConvex
  refine le_sInf ?_
  intro μ hμ
  rcases hμ with ⟨t, ht, rfl, -⟩
  exact_mod_cast (le_of_lt ht)

/-- Feasibility at a smaller scale implies feasibility at a larger scale. -/
private lemma perspective_isUpperSet {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_conv : ConvexFunctionOn (S := (Set.univ : Set (Fin n → ℝ))) f) (hf0 : f 0 = 0)
    {x : Fin n → ℝ} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hle : (s : EReal) * f ((s⁻¹) • x) ≤ (1 : EReal)) :
    (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal) := by
  by_cases hst' : s = t
  · subst hst'
    simpa using hle
  have htpos : 0 < t := lt_of_lt_of_le hs hst
  set a : ℝ := s / t
  have ha_pos : 0 < a := by
    dsimp [a]
    exact div_pos hs htpos
  have ha_lt : a < 1 := by
    have hstlt : s < t := lt_of_le_of_ne hst hst'
    dsimp [a]
    exact (div_lt_one htpos).2 hstlt
  have hnotbot : ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), f x ≠ (⊥ : EReal) := by
    intro x hx hbot
    have h0le : (0 : EReal) ≤ (⊥ : EReal) := by
      simpa [hbot] using (hf_nonneg x)
    have hbotlt : (⊥ : EReal) < (0 : EReal) := by simp
    exact (not_le_of_gt hbotlt) h0le
  have hseg :
      f ((1 - a) • (0 : Fin n → ℝ) + a • ((s⁻¹) • x)) ≤
        ((1 - a : ℝ) : EReal) * f (0 : Fin n → ℝ) + ((a : ℝ) : EReal) * f ((s⁻¹) • x) :=
    (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → ℝ))) (f := f)
        (hC := convex_univ) (hnotbot := hnotbot)).1 hf_conv
      (0 : Fin n → ℝ) (by simp) ((s⁻¹) • x) (by simp) a ha_pos ha_lt
  have hsmul : a • ((s⁻¹) • x) = (t⁻¹) • x := by
    have hsne : (s : ℝ) ≠ 0 := by linarith
    have htne : (t : ℝ) ≠ 0 := by linarith
    calc
      a • ((s⁻¹) • x) = (a * s⁻¹) • x := by simp [smul_smul]
      _ = (t⁻¹) • x := by
        dsimp [a]
        field_simp [hsne, htne]
  have hineq :
      f ((t⁻¹) • x) ≤ ((a : ℝ) : EReal) * f ((s⁻¹) • x) := by
    simpa [hsmul, hf0, smul_zero, zero_add] using hseg
  have ht_nonneg : (0 : EReal) ≤ (t : EReal) := by exact_mod_cast (le_of_lt htpos)
  have hmul :
      (t : EReal) * f ((t⁻¹) • x) ≤
        (t : EReal) * (((a : ℝ) : EReal) * f ((s⁻¹) • x)) :=
    mul_le_mul_of_nonneg_left hineq ht_nonneg
  have htne : (t : ℝ) ≠ 0 := by linarith
  have hmul_ta : (t : EReal) * ((a : ℝ) : EReal) = (s : EReal) := by
    dsimp [a]
    rw [← EReal.coe_mul]
    field_simp [htne]
  have hmul' :
      (t : EReal) * (((a : ℝ) : EReal) * f ((s⁻¹) • x)) =
        (s : EReal) * f ((s⁻¹) • x) := by
    calc
      (t : EReal) * (((a : ℝ) : EReal) * f ((s⁻¹) • x)) =
          ((t : EReal) * ((a : ℝ) : EReal)) * f ((s⁻¹) • x) := by
            simp [mul_assoc]
      _ = (s : EReal) * f ((s⁻¹) • x) := by simp [hmul_ta]
  have hfinal :
      (t : EReal) * f ((t⁻¹) • x) ≤ (s : EReal) * f ((s⁻¹) • x) := by
    simpa [hmul'] using hmul
  exact le_trans hfinal hle

/-- Obverse at a positive scalar equals the perspective sublevel inequality. -/
lemma obverseConvex_le_coe_pos_iff_perspective_le_one {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    {x : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    obverseConvex f x ≤ (lam : EReal) ↔ (lam : EReal) * f ((lam⁻¹) • x) ≤ (1 : EReal) := by
  classical
  let T : Set ℝ :=
    {t : ℝ | 0 < t ∧ (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal)}
  have hT_bdd : BddBelow T := by
    refine ⟨0, ?_⟩
    intro t ht
    exact le_of_lt ht.1
  have hset :
      {μ : EReal |
          ∃ t : ℝ,
            0 < t ∧ μ = (t : EReal) ∧
              (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal)} =
        (fun t : ℝ => (t : EReal)) '' T := by
    simpa [T] using (obverseConvex_set_eq_image_pos f x)
  constructor
  · intro hle
    have hT_ne : T.Nonempty := by
      by_contra hT_ne
      have hT_empty : T = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro t ht
        exact hT_ne ⟨t, ht⟩
      have hObv : obverseConvex f x = ⊤ := by
        simp [obverseConvex, hset, hT_empty]
      have hcontr : ¬ (⊤ : EReal) ≤ (lam : EReal) := not_top_le_coe lam
      have hle' := hle
      simp [hObv] at hle'
    have hObv :
        obverseConvex f x = ((sInf T : ℝ) : EReal) := by
      calc
        obverseConvex f x =
            sInf ((fun t : ℝ => (t : EReal)) '' T) := by
              simp [obverseConvex, hset]
        _ = ((sInf T : ℝ) : EReal) :=
            sInf_coe_image_eq_sInf_real (A := T) hT_ne hT_bdd
    have hle_real : sInf T ≤ lam := by
      have hle' : ((sInf T : ℝ) : EReal) ≤ (lam : EReal) := by
        simpa [hObv] using hle
      exact (EReal.coe_le_coe_iff).1 hle'
    have hUpper :
        ∀ {s t : ℝ}, 0 < s → s ≤ t →
          (s : EReal) * f ((s⁻¹) • x) ≤ (1 : EReal) →
            (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal) := by
      intro s t hs hst hle
      have hf_conv : ConvexFunctionOn (S := (Set.univ : Set (Fin n → ℝ))) f := by
        simpa [ConvexFunction] using hf_closed.1
      exact perspective_isUpperSet (f := f) hf_nonneg hf_conv hf0 (x := x) hs hst hle
    have hsub :
        ∀ α : ℝ, IsClosed {y | f y ≤ (α : EReal)} :=
      (lowerSemicontinuous_iff_isClosed_real_sublevelSets f).1 hf_closed.2
    have hmem_eps : ∀ ε : ℝ, 0 < ε → (lam + ε) ∈ T := by
      intro ε hε
      have hlt : sInf T < lam + ε := by linarith
      rcases exists_lt_of_csInf_lt hT_ne hlt with ⟨t, htT, htlt⟩
      have hle' : t ≤ lam + ε := le_of_lt htlt
      have hpos : 0 < t := htT.1
      have hle_pers :
          (lam + ε : EReal) * f (((lam + ε)⁻¹) • x) ≤ (1 : EReal) :=
        hUpper hpos hle' htT.2
      exact ⟨by linarith, hle_pers⟩
    set tSeq : ℕ → ℝ := fun n => lam + (n : ℝ)⁻¹
    have htend : Filter.Tendsto tSeq Filter.atTop (𝓝 lam) := by
      simpa [tSeq] using
        (tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have htend_inv : Filter.Tendsto (fun n => (tSeq n)⁻¹) Filter.atTop (𝓝 (lam⁻¹)) :=
      (Filter.Tendsto.inv₀ htend (ne_of_gt hlam))
    have hcont_smul : Continuous (fun r : ℝ => r • x) :=
      continuous_id.smul continuous_const
    have htend_smul :
        Filter.Tendsto (fun n => (tSeq n)⁻¹ • x) Filter.atTop (𝓝 ((lam⁻¹) • x)) :=
      (hcont_smul.tendsto (lam⁻¹)).comp htend_inv
    have hmem_sublevel :
        ∀ᶠ n in Filter.atTop, (tSeq n)⁻¹ • x ∈ {y | f y ≤ (lam⁻¹ : EReal)} := by
      refine Filter.eventually_atTop.2 ?_
      refine ⟨1, ?_⟩
      intro n hn
      have hnpos : 0 < (n : ℝ) := by
        exact_mod_cast (Nat.succ_le_iff.mp hn)
      have htn : tSeq n ∈ T := hmem_eps ((n : ℝ)⁻¹) (by
        simpa using (inv_pos.mpr hnpos))
      have hle_t :
          f ((tSeq n)⁻¹ • x) ≤ ((tSeq n)⁻¹ : EReal) :=
        (mul_le_one_iff_le_inv_pos (t := tSeq n) htn.1 (hf_nonneg _)).1 htn.2
      have hle_inv : (tSeq n)⁻¹ ≤ lam⁻¹ := by
        have hle_tseq : lam ≤ tSeq n := by
          dsimp [tSeq]
          have hpos : 0 ≤ (n : ℝ)⁻¹ := by
            exact inv_nonneg.mpr (le_of_lt hnpos)
          exact le_add_of_nonneg_right hpos
        simpa [one_div] using (one_div_le_one_div_of_le hlam hle_tseq)
      have hle_inv' : ((tSeq n)⁻¹ : EReal) ≤ (lam⁻¹ : EReal) := by
        exact (EReal.coe_le_coe_iff).2 hle_inv
      exact le_trans hle_t hle_inv'
    have hmem_lim :
        (lam⁻¹) • x ∈ {y | f y ≤ (lam⁻¹ : EReal)} :=
      (hsub (lam⁻¹)).mem_of_tendsto htend_smul hmem_sublevel
    have hle_inv : f ((lam⁻¹) • x) ≤ (lam⁻¹ : EReal) := by
      simpa using hmem_lim
    exact (mul_le_one_iff_le_inv_pos (t := lam) hlam (hf_nonneg _)).2 hle_inv
  · intro hle
    exact obverseConvex_le_coe_pos_of_perspective_le_one (f := f) hlam x hle

/-- If `f 0 = 0`, then the obverse of `f` also vanishes at zero. -/
lemma obverseConvex.zero {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf0 : f 0 = 0) : obverseConvex f 0 = 0 := by
  classical
  unfold obverseConvex
  have hset :
      {μ : EReal |
          ∃ t : ℝ,
            0 < t ∧ μ = (t : EReal) ∧
              (t : EReal) * f (0 : Fin n → ℝ) ≤ (1 : EReal)} =
        {μ : EReal | ∃ t : ℝ, 0 < t ∧ μ = (t : EReal)} := by
    ext μ
    constructor
    · rintro ⟨t, ht, rfl, -⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have hle : (t : EReal) * f (0 : Fin n → ℝ) ≤ (1 : EReal) := by
        simp [hf0]
      exact ⟨t, ht, rfl, hle⟩
  have hpos :
      sInf {μ : EReal | ∃ t : ℝ, 0 < t ∧ μ = (t : EReal)} = (0 : EReal) := by
    simpa using (sInf_pos_real_eq_zero)
  simp [smul_zero, hset, hpos]

/-- Obverse sublevel inequality is equivalent to a reciprocal bound on `f`. -/
lemma obverseConvex.le_coe_iff_le_inv {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    {x : Fin n → ℝ} {α : ℝ} (hα : 0 < α) :
    obverseConvex f x ≤ (α : EReal) ↔ f ((α⁻¹) • x) ≤ ((α⁻¹ : ℝ) : EReal) := by
  have hiff :=
    (obverseConvex_le_coe_pos_iff_perspective_le_one f hf_nonneg hf_closed hf0
      (x := x) (lam := α) hα)
  have hnonneg : (0 : EReal) ≤ f ((α⁻¹) • x) := hf_nonneg _
  have hmul :=
    (mul_le_one_iff_le_inv_pos (t := α) (a := f ((α⁻¹) • x)) hα hnonneg)
  exact hiff.trans hmul

/-- For a nonnegative closed convex `f` vanishing at zero, the `α` sublevel of its obverse
is the `α`-scaled image of the `α⁻¹` sublevel of `f` when `α > 0`. -/
theorem obverseConvex.sublevel_eq_smul {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    (hg : g = obverseConvex f) {α : ℝ} (hα : 0 < α) :
    {x | g x ≤ (α : EReal)} = α • {x | f x ≤ ((α⁻¹ : ℝ) : EReal)} := by
  classical
  subst hg
  ext x
  constructor
  · intro hx
    have hx' :
        f ((α⁻¹) • x) ≤ ((α⁻¹ : ℝ) : EReal) :=
      (obverseConvex.le_coe_iff_le_inv (f := f) hf_nonneg hf_closed hf0 (x := x) hα).1
        hx
    have hx'' : (α⁻¹) • x ∈ {x | f x ≤ ((α⁻¹ : ℝ) : EReal)} := by
      simpa using hx'
    have hαne : (α : ℝ) ≠ 0 := ne_of_gt hα
    exact
      (Set.mem_smul_set_iff_inv_smul_mem₀ (ha := hαne) {x | f x ≤ ((α⁻¹ : ℝ) : EReal)} x).2
        hx''
  · intro hx
    have hαne : (α : ℝ) ≠ 0 := ne_of_gt hα
    have hx' :
        (α⁻¹) • x ∈ {x | f x ≤ ((α⁻¹ : ℝ) : EReal)} :=
      (Set.mem_smul_set_iff_inv_smul_mem₀ (ha := hαne) {x | f x ≤ ((α⁻¹ : ℝ) : EReal)} x).1
        hx
    have hx'' : f ((α⁻¹) • x) ≤ ((α⁻¹ : ℝ) : EReal) := by
      simpa using hx'
    exact
      (obverseConvex.le_coe_iff_le_inv (f := f) hf_nonneg hf_closed hf0 (x := x) hα).2
        hx''

/-- Normalize a dilation inequality in `EReal` to a `≤ 1` form. -/
private lemma dilation_le_iff_scaled_le_one {lam mu : ℝ} (hmu : 0 < mu) (A : EReal) :
    ((lam : EReal) * A ≤ (mu : EReal)) ↔
      (((lam / mu) : ℝ) : EReal) * A ≤ (1 : EReal) := by
  have hcoeff : mu * (lam / mu) = lam := by
    field_simp
  have h := (EReal.mulPosOrderIso mu hmu).le_iff_le
    (x := ((lam / mu : ℝ) : EReal) * A) (y := 1)
  simpa only [EReal.mulPosOrderIso_apply, mul_one, ← mul_assoc, ← EReal.coe_mul, hcoeff]
    using h

/-- Divide a dilated obverse inequality by a positive scalar. -/
private lemma obverse_dilation_le_iff_obverse_le_div {n : ℕ} {f : (Fin n → ℝ) → EReal}
    {x : Fin n → ℝ} {lam mu : ℝ} (hmu : 0 < mu) :
    ((mu : EReal) * obverseConvex f ((mu⁻¹) • x) ≤ (lam : EReal)) ↔
      obverseConvex f ((mu⁻¹) • x) ≤ (((lam / mu) : ℝ) : EReal) := by
  have hcoeff : mu * (lam / mu) = lam := by
    field_simp
  simpa only [EReal.mulPosOrderIso_apply, ← EReal.coe_mul, hcoeff] using
    (EReal.mulPosOrderIso mu hmu).le_iff_le
      (x := obverseConvex f (mu⁻¹ • x)) (y := ((lam / mu : ℝ) : EReal))

/-- Combine reciprocal scalings in a nested `smul`. -/
private lemma inv_div_inv_smul_smul_eq_inv_smul {n : ℕ} {x : Fin n → ℝ} {lam mu : ℝ}
    (hmu : 0 < mu) :
    (((lam / mu)⁻¹ : ℝ) • ((mu⁻¹) • x)) = (lam⁻¹) • x := by
  rw [inv_div, smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hmu.ne', one_mul]

/-- For a nonnegative closed convex `f` vanishing at zero and its obverse `g`,
the dilation of `f` by `lam > 0` is bounded above at `x` by `mu > 0` exactly when
the dilation of `g` by `mu` is bounded above at `x` by `lam`. -/
lemma obverseConvex.dilation_le_iff {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    (hg : g = obverseConvex f) (x : Fin n → ℝ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    ((lam : EReal) * f ((lam⁻¹) • x) ≤ (mu : EReal)) ↔
      ((mu : EReal) * g ((mu⁻¹) • x) ≤ (lam : EReal)) := by
  classical
  subst hg
  have ht : 0 < lam / mu := div_pos hlam hmu
  have hscale :
      ((lam : EReal) * f ((lam⁻¹) • x) ≤ (mu : EReal)) ↔
        (((lam / mu) : ℝ) : EReal) * f ((lam⁻¹) • x) ≤ (1 : EReal) :=
    dilation_le_iff_scaled_le_one (lam := lam) (mu := mu) hmu (A := f ((lam⁻¹) • x))
  have hobv :
      obverseConvex f ((mu⁻¹) • x) ≤ (((lam / mu) : ℝ) : EReal) ↔
        (((lam / mu) : ℝ) : EReal) *
            f ((((lam / mu)⁻¹ : ℝ) • ((mu⁻¹) • x))) ≤ (1 : EReal) := by
    simpa using
      (obverseConvex_le_coe_pos_iff_perspective_le_one f hf_nonneg hf_closed hf0
        (x := (mu⁻¹) • x) (lam := lam / mu) ht)
  have hsmul :
      (((lam / mu)⁻¹ : ℝ) • ((mu⁻¹) • x)) = (lam⁻¹) • x :=
    inv_div_inv_smul_smul_eq_inv_smul (x := x) (lam := lam) (mu := mu) hmu
  have hdiv :
      ((mu : EReal) * obverseConvex f ((mu⁻¹) • x) ≤ (lam : EReal)) ↔
        obverseConvex f ((mu⁻¹) • x) ≤ (((lam / mu) : ℝ) : EReal) :=
    obverse_dilation_le_iff_obverse_le_div (f := f) (x := x) (lam := lam) (mu := mu) hmu
  calc
    ((lam : EReal) * f ((lam⁻¹) • x) ≤ (mu : EReal)) ↔
        (((lam / mu) : ℝ) : EReal) * f ((lam⁻¹) • x) ≤ (1 : EReal) := hscale
    _ ↔ (((lam / mu) : ℝ) : EReal) *
          f ((((lam / mu)⁻¹ : ℝ) • ((mu⁻¹) • x))) ≤ (1 : EReal) := by
        -- rewrite the argument of `f` using the scaling identity
        rw [← hsmul]
    _ ↔ obverseConvex f ((mu⁻¹) • x) ≤ (((lam / mu) : ℝ) : EReal) := hobv.symm
    _ ↔ ((mu : EReal) * obverseConvex f ((mu⁻¹) • x) ≤ (lam : EReal)) := hdiv.symm

/-- Sublevel sets of the obverse match those of the perspective. -/
lemma obverseConvex.sublevel_eq_perspective {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    (hg : g = obverseConvex f) {α : ℝ} (hα : 0 < α) :
    {x | g x ≤ (α : EReal)} =
      {x | ((α : EReal) * f ((α⁻¹) • x)) ≤ (1 : EReal)} := by
  classical
  subst hg
  ext x
  simpa using
    (obverseConvex_le_coe_pos_iff_perspective_le_one f hf_nonneg hf_closed hf0
      (x := x) (lam := α) hα)

/-- Perspective sublevel sets are homothetic to those of `f`. -/
lemma obverseConvex.perspective_sublevel_eq_smul {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    (hg : g = obverseConvex f) {α : ℝ} (hα : 0 < α) :
    {x | ((α : EReal) * f ((α⁻¹) • x)) ≤ (1 : EReal)} =
      α • {x | f x ≤ ((α⁻¹ : ℝ) : EReal)} := by
  have hpersp :=
    obverseConvex.sublevel_eq_perspective (n := n) (f := f) (g := g) hf_nonneg
      hf_closed hf0 hg (α := α) hα
  have hsmul :=
    obverseConvex.sublevel_eq_smul (n := n) (f := f) (g := g) hf_nonneg hf_closed
      hf0 hg (α := α) hα
  exact hpersp.symm.trans hsmul

/-- For a nonnegative closed convex `f` vanishing at zero and `α > 0`, the `α` sublevel
of its obverse equals the unit sublevel of the perspective slice
`x ↦ α * f (α⁻¹ • x)`, which equals the `α`-scaled `α⁻¹` sublevel of `f`. -/
theorem obverseConvex.sublevel_eq_perspective_and_smul {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf0 : f 0 = 0) (hg : g = obverseConvex f) {α : ℝ} (hα : 0 < α) :
    let fα : (Fin n → ℝ) → EReal := fun x => (α : EReal) * f ((α⁻¹) • x)
    {x | g x ≤ (α : EReal)} = {x | fα x ≤ (1 : EReal)} ∧
      {x | fα x ≤ (1 : EReal)} = α • {x | f x ≤ ((α⁻¹ : ℝ) : EReal)} := by
  have hpersp :
      {x | g x ≤ (α : EReal)} =
        {x | ((α : EReal) * f ((α⁻¹) • x)) ≤ (1 : EReal)} :=
    obverseConvex.sublevel_eq_perspective (n := n) (f := f) (g := g) hf_nonneg
      hf_closed hf0 hg (α := α) hα
  have hsmul :
      {x | ((α : EReal) * f ((α⁻¹) • x)) ≤ (1 : EReal)} =
        α • {x | f x ≤ ((α⁻¹ : ℝ) : EReal)} :=
    obverseConvex.perspective_sublevel_eq_smul (n := n) (f := f) (g := g) hf_nonneg hf_closed
      hf0 hg (α := α) hα
  simpa (config := { zeta := true }) using And.intro hpersp hsmul
