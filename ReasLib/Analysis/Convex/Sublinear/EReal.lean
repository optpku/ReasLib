/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.PositiveHomogeneous
public import ReasLib.Data.EReal.SMul
public import ReasLib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sublinear extended-real functions

For a positively homogeneous function on a finite real coordinate space
that avoids `⊥`, convexity is equivalent to subadditivity. Under
properness, this gives finite sum bounds and a Jensen inequality with
arbitrary positive weights.

A positively homogeneous proper convex function is linear on a subspace
exactly when it is odd there. It suffices to check oddness on a basis.
Positive homogeneity itself is equivalent to stability of the real-height
epigraph under positive rescaling.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 4.
-/

public section

open scoped BigOperators

/-- A convex positively homogeneous extended-real function that avoids `⊥` is subadditive. -/
lemma subadditive_of_convex_posHom {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f) (hconv : ConvexFunction f) (hnotbot : ∀ x, f x ≠ ⊥) :
    ∀ x y : Fin n → Real, f (x + y) ≤ f x + f y := by
  have hconv' : ConvexFunctionOn (Set.univ) f := by
    simpa [ConvexFunction] using hconv
  have hseg :=
    (convexFunctionOn_iff_segment_inequality (C := Set.univ) (f := f)
      (hC := convex_univ)
      (hnotbot := by
        intro x hx
        simpa using hnotbot x)).1 hconv'
  intro x y
  have h := hseg ((2 : Real) • x) (by simp) ((2 : Real) • y) (by simp)
    ((2 : Real)⁻¹) (by norm_num) (by norm_num)
  have hhalf : (1 - (2 : Real)⁻¹) = (2 : Real)⁻¹ := by
    norm_num
  have hcomb :
      (1 - (2 : Real)⁻¹) • ((2 : Real) • x) + (2 : Real)⁻¹ • ((2 : Real) • y) = x + y := by
    calc
      (1 - (2 : Real)⁻¹) • ((2 : Real) • x) + (2 : Real)⁻¹ • ((2 : Real) • y)
          = ((2 : Real)⁻¹ * 2) • x + ((2 : Real)⁻¹ * 2) • y := by
              simp [smul_smul, hhalf]
      _ = x + y := by
              simp
  have h' :
      f (x + y) ≤ ((2 : Real)⁻¹ : EReal) * f ((2 : Real) • x) +
        ((2 : Real)⁻¹ : EReal) * f ((2 : Real) • y) := by
    have h' := h
    rw [hcomb] at h'
    rw [hhalf] at h'
    simpa [EReal.coe_inv] using h'
  have hx : f ((2 : Real) • x) = ((2 : ℝ) : EReal) * f x := by
    simpa [EReal.real_smul_def] using
      hpos.map_smul_of_pos (a := 2) (by norm_num) x
  have hy : f ((2 : Real) • y) = ((2 : ℝ) : EReal) * f y := by
    simpa [EReal.real_smul_def] using
      hpos.map_smul_of_pos (a := 2) (by norm_num) y
  have hscale : ((2 : Real)⁻¹ : EReal) * ((2 : ℝ) : EReal) = (1 : EReal) := by
    calc
      ((2 : Real)⁻¹ : EReal) * ((2 : ℝ) : EReal)
          = (((2 : Real)⁻¹ * 2 : Real) : EReal) := by
              exact (EReal.coe_mul ((2 : Real)⁻¹) 2).symm
      _ = (1 : EReal) := by norm_num
  have hmul : ∀ z : EReal, ((2 : Real)⁻¹ : EReal) * (((2 : ℝ) : EReal) * z) = z := by
    intro z
    calc
      ((2 : Real)⁻¹ : EReal) * (((2 : ℝ) : EReal) * z)
          = (((2 : Real)⁻¹ : EReal) * ((2 : ℝ) : EReal)) * z := by
              simpa using (mul_assoc ((2 : Real)⁻¹ : EReal) ((2 : ℝ) : EReal) z).symm
      _ = (1 : EReal) * z := by simp [hscale]
      _ = z := by simp
  calc
    f (x + y) ≤ ((2 : Real)⁻¹ : EReal) * f ((2 : Real) • x) +
        ((2 : Real)⁻¹ : EReal) * f ((2 : Real) • y) := h'
    _ = ((2 : Real)⁻¹ : EReal) * (((2 : ℝ) : EReal) * f x) +
        ((2 : Real)⁻¹ : EReal) * (((2 : ℝ) : EReal) * f y) := by
          rw [hx, hy]
    _ = f x + f y := by
          simp [hmul]

/-- Subadditivity and positive homogeneity yield the segment inequality. -/
lemma segment_inequality_of_subadditive_posHom {E : Type*} [Add E] [SMul ℝ E] {f : E → EReal}
    (hpos : PositivelyHomogeneous f)
    (hsub : ∀ x y : E, f (x + y) ≤ f x + f y) :
    ∀ x y : E, ∀ t : Real, 0 < t → t < 1 →
      f ((1 - t) • x + t • y) ≤
        ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
  intro x y t ht0 ht1
  simpa only [hpos.map_smul_of_pos (sub_pos.mpr ht1) x,
    hpos.map_smul_of_pos ht0 y, EReal.real_smul_def] using hsub ((1 - t) • x) (t • y)

/-- A subadditive positively homogeneous extended-real function that avoids `⊥` is convex. -/
lemma convex_of_subadditive_posHom {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hsub : ∀ x y : Fin n → Real, f (x + y) ≤ f x + f y)
    (hnotbot : ∀ x, f x ≠ ⊥) :
    ConvexFunction f := by
  have hseg := segment_inequality_of_subadditive_posHom hpos hsub
  have hconv : ConvexFunctionOn (Set.univ) f := by
    refine (convexFunctionOn_iff_segment_inequality (C := Set.univ) (f := f)
      (hC := convex_univ)
      (hnotbot := by
        intro x hx
        simpa using hnotbot x)).2 ?_
    intro x hx y hy t ht0 ht1
    simpa using hseg x y t ht0 ht1
  simpa [ConvexFunction] using hconv

/-- A positively homogeneous function `f` from `R^n` to `(-∞, +∞]` is
convex iff `f (x + y) ≤ f x + f y` for every `x` and `y` in `R^n`. -/
theorem convexFunction_iff_subadditive_of_posHom {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f) (hnotbot : ∀ x, f x ≠ ⊥) :
    ConvexFunction f ↔ ∀ x y : Fin n → Real, f (x + y) ≤ f x + f y := by
  constructor
  · intro hconv
    exact subadditive_of_convex_posHom (hpos := hpos) hconv hnotbot
  · intro hsub
    exact convex_of_subadditive_posHom (hpos := hpos) hsub hnotbot

/-- A positively homogeneous proper convex function satisfies Jensen’s inequality for
a nonempty finite collection of points with strictly positive weights, without requiring
the weights to sum to one. -/
lemma convexFunction_jensen_inequality_of_posHom_proper {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f) :
    ∀ m : Nat, m ≠ 0 → ∀ w : Fin m → Real, ∀ x : Fin m → (Fin n → Real),
      (∀ i, 0 < w i) →
        f (Finset.univ.sum (fun i => w i • x i)) ≤
          Finset.univ.sum (fun i => ((w i : Real) : EReal) * f (x i)) := by
  classical
  intro m hm w x hwpos
  let s : Real := Finset.univ.sum w
  have hs_pos : 0 < s := by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let i0 : Fin m := ⟨0, hm_pos⟩
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w i := by
      intro i hi
      exact le_of_lt (hwpos i)
    have hpos : ∃ i ∈ (Finset.univ : Finset (Fin m)), 0 < w i := by
      exact ⟨i0, by simp, hwpos i0⟩
    have hsum : 0 < Finset.univ.sum w := Finset.sum_pos' hnonneg hpos
    simpa [s] using hsum
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  let w' : Fin m → Real := fun i => w i / s
  have hw'_nonneg : ∀ i, 0 ≤ w' i := by
    intro i
    exact div_nonneg (le_of_lt (hwpos i)) (le_of_lt hs_pos)
  have hsum_w' : Finset.univ.sum w' = 1 := by
    have hsum_w' :
        (Finset.univ.sum w') = (Finset.univ.sum w) / s := by
      simpa [w'] using
        (Finset.sum_div (s := Finset.univ) (f := w) (a := s)).symm
    calc
      Finset.univ.sum w' = (Finset.univ.sum w) / s := hsum_w'
      _ = s / s := by simp [s]
      _ = (1 : Real) := by simp [hs_ne]
  have hconv : ConvexFunctionOn (Set.univ) f := hproper.1
  have hjensen :=
    jensen_inequality_of_convexFunctionOn_univ (f := f) hconv
      (by
        intro y
        exact hproper.2.2 y (by simp))
      m w' x hw'_nonneg hsum_w'
  have hcoeff : ∀ i, w i = s * w' i := by
    intro i
    have : w i = s * (w i / s) := by
      field_simp [hs_ne]
    simpa [w'] using this
  have hsum_w :
      Finset.univ.sum (fun i => w i • x i) =
        s • Finset.univ.sum (fun i => w' i • x i) := by
    calc
      Finset.univ.sum (fun i => w i • x i) =
          Finset.univ.sum (fun i => (s * w' i) • x i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [← hcoeff i]
      _ = Finset.univ.sum (fun i => s • (w' i • x i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [smul_smul]
      _ = s • Finset.univ.sum (fun i => w' i • x i) := by
            simpa using
              (Finset.smul_sum (s := Finset.univ)
                (f := fun i => w' i • x i) (r := s)).symm
  have hs_nonneg : (0 : EReal) ≤ (s : EReal) :=
    EReal.coe_nonneg.mpr (le_of_lt hs_pos)
  have hmul :
      (s : EReal) * f (Finset.univ.sum (fun i => w' i • x i)) ≤
        (s : EReal) *
          (Finset.univ.sum (fun i => ((w' i : Real) : EReal) * f (x i))) := by
    exact mul_le_mul_of_nonneg_left hjensen hs_nonneg
  have hsum_scale :
      (s : EReal) *
          (Finset.univ.sum (fun i => ((w' i : Real) : EReal) * f (x i))) =
        Finset.univ.sum (fun i => ((w i : Real) : EReal) * f (x i)) := by
    have hmul_sum :=
      EReal.mul_finset_sum_of_nonneg_of_ne_top (s : EReal) hs_nonneg
        (EReal.coe_ne_top s) Finset.univ (fun i => ((w' i : Real) : EReal) * f (x i))
    calc
      (s : EReal) *
          (Finset.univ.sum (fun i => ((w' i : Real) : EReal) * f (x i))) =
          Finset.univ.sum (fun i =>
            (s : EReal) * (((w' i : Real) : EReal) * f (x i))) := by
              simpa using hmul_sum
      _ = Finset.univ.sum (fun i => ((w i : Real) : EReal) * f (x i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hw : s * w' i = w i := (hcoeff i).symm
            calc
              (s : EReal) * (((w' i : Real) : EReal) * f (x i)) =
                  ((s : EReal) * ((w' i : Real) : EReal)) * f (x i) := by
                    simp [mul_assoc]
              _ = ((s * w' i : Real) : EReal) * f (x i) := by
                    simp [EReal.coe_mul]
              _ = ((w i : Real) : EReal) * f (x i) := by
                    simp [hw]
  calc
    f (Finset.univ.sum (fun i => w i • x i)) =
        f (s • Finset.univ.sum (fun i => w' i • x i)) := by
          rw [hsum_w]
    _ = (s : EReal) * f (Finset.univ.sum (fun i => w' i • x i)) := by
          simpa only [EReal.real_smul_def] using
            hpos.map_smul_of_pos hs_pos (Finset.univ.sum (fun i => w' i • x i))
    _ ≤ (s : EReal) *
          (Finset.univ.sum (fun i => ((w' i : Real) : EReal) * f (x i))) := hmul
    _ = Finset.univ.sum (fun i => ((w i : Real) : EReal) * f (x i)) := hsum_scale

/-- For a positively homogeneous proper convex function, `f 0` is nonnegative. -/
lemma posHom_zero_nonneg {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f) :
    (0 : EReal) ≤ f 0 := by
  have hnotbot : f 0 ≠ (⊥ : EReal) := hproper.2.2 0 (by simp)
  cases h0 : f 0 using EReal.rec with
  | bot =>
      exfalso
      exact hnotbot (by simp [h0])
  | top =>
      simp
  | coe r =>
      have hpos0 := hpos.map_smul_of_pos (a := 2) (by norm_num) (0 : Fin n → Real)
      have hpos0' : (r : EReal) = ((2 : Real) : EReal) * (r : EReal) := by
        simpa [h0, EReal.real_smul_def] using hpos0
      have hpos0'' : (r : EReal) = ((2 * r : Real) : EReal) := by
        calc
          (r : EReal) = ((2 : Real) : EReal) * (r : EReal) := hpos0'
          _ = ((2 * r : Real) : EReal) := by
            exact (EReal.coe_mul (2 : Real) r).symm
      have hreal : r = 2 * r := (EReal.coe_eq_coe_iff).1 hpos0''
      have hr : r = 0 := by linarith
      simp [hr]

/-- Proper convexity plus positive homogeneity yield subadditivity. -/
lemma subadditive_of_posHom_proper {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f) :
    ∀ x y : Fin n → Real, f (x + y) ≤ f x + f y := by
  have hconv : ConvexFunction f := by
    have hconv_on : ConvexFunctionOn (Set.univ) f := hproper.1
    simpa [ConvexFunction] using hconv_on
  exact subadditive_of_convex_posHom (hpos := hpos) hconv
    (by intro x; exact hproper.2.2 x (by simp))

/-- If `f` is a positively homogeneous proper convex function, then
`f (-x) ≥ -f x` for every `x`. -/
lemma convexFunction_neg_ge_neg_of_posHom_proper {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f) :
    ∀ x : Fin n → Real, f (-x) ≥ -f x := by
  intro x
  have hsub := subadditive_of_posHom_proper (hpos := hpos) (hproper := hproper)
  have h0le : (0 : EReal) ≤ f 0 :=
    posHom_zero_nonneg (hpos := hpos) (hproper := hproper)
  have hxbot : f x ≠ (⊥ : EReal) := hproper.2.2 x (by simp)
  have hxbott : f (-x) ≠ (⊥ : EReal) := hproper.2.2 (-x) (by simp)
  have hsum : (0 : EReal) ≤ f x + f (-x) := by
    have h0 : f 0 ≤ f x + f (-x) := by
      have h := hsub x (-x)
      simpa using h
    exact le_trans h0le h0
  have hneg : -f x ≤ f (-x) :=
    EReal.neg_le_of_add_nonneg_of_ne_bot (ha := hxbot) (hb := hxbott) hsum
  exact hneg

/-- Oddness at a point rules out the value `⊤`. -/
lemma ne_top_of_neg_eq_neg {n : Nat} {f : (Fin n → Real) → EReal}
    (hproper : ProperConvexFunctionOn (Set.univ) f) {x : Fin n → Real}
    (hneg : f (-x) = -f x) : f x ≠ (⊤ : EReal) := by
  intro hx
  have hbot : f (-x) = (⊥ : EReal) := by simpa [hx] using hneg
  exact hproper.2.2 (-x) (by simp) hbot

/-- Under oddness at `x`, `f x` can be rewritten as a real. -/
lemma coe_toReal_of_neg_eq_neg {n : Nat} {f : (Fin n → Real) → EReal}
    (hproper : ProperConvexFunctionOn (Set.univ) f) {x : Fin n → Real}
    (hneg : f (-x) = -f x) : ((f x).toReal : EReal) = f x := by
  have hxbot : f x ≠ (⊥ : EReal) := hproper.2.2 x (by simp)
  have hxtop : f x ≠ (⊤ : EReal) := ne_top_of_neg_eq_neg (hproper := hproper) hneg
  simpa using (EReal.coe_toReal (x := f x) (hx := hxtop) (h'x := hxbot))

/-- Oddness at a vector extends positive homogeneity to all real scalars. -/
lemma posHom_all_real_of_neg_vec {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f) {v : Fin n → Real}
    (hnegv : f (-v) = -f v) :
    ∀ t : Real, f (t • v) = (t : EReal) * f v := by
  have hsub := subadditive_of_posHom_proper (hpos := hpos) (hproper := hproper)
  have hv_coe : ((f v).toReal : EReal) = f v :=
    coe_toReal_of_neg_eq_neg (hproper := hproper) hnegv
  have h0le : (0 : EReal) ≤ f 0 :=
    posHom_zero_nonneg (hpos := hpos) (hproper := hproper)
  have h0le' : f 0 ≤ (0 : EReal) := by
    have h' : f 0 ≤ f v + f (-v) := by
      have h := hsub v (-v)
      simpa using h
    have hsum : f v + f (-v) = (0 : EReal) := by
      have hv_coe' : f v = ((f v).toReal : EReal) := by
        simpa using hv_coe.symm
      have hv_neg_coe' : -f v = -((f v).toReal : EReal) := by
        simpa using congrArg Neg.neg hv_coe'
      calc
        f v + f (-v) = f v + -f v := by
          simp [hnegv]
        _ = ((f v).toReal : EReal) + -f v := by
          simpa using congrArg (fun z : EReal => z + -f v) hv_coe'
        _ = ((f v).toReal : EReal) + -((f v).toReal : EReal) := by
          simpa using congrArg (fun z : EReal => ((f v).toReal : EReal) + z) hv_neg_coe'
        _ = ((f v).toReal : EReal) + ((-(f v).toReal : Real) : EReal) := by
          simp [EReal.coe_neg]
        _ = (((f v).toReal + -(f v).toReal : Real) : EReal) := by
          simpa using (EReal.coe_add (f v).toReal (-(f v).toReal)).symm
        _ = (0 : EReal) := by simp
    simpa [hsum] using h'
  have h0 : f 0 = (0 : EReal) := le_antisymm h0le' h0le
  intro t
  by_cases ht : t = 0
  · subst ht
    simp [h0]
  · by_cases htpos : 0 < t
    · simpa only [EReal.real_smul_def] using hpos.map_smul_of_pos htpos v
    · have htneg : t < 0 := lt_of_le_of_ne (le_of_not_gt htpos) ht
      have htpos' : 0 < -t := by linarith
      have hpos' := hpos.map_smul_of_pos htpos' (-v)
      calc
        f (t • v) = f ((-t) • (-v)) := by
          simp
        _ = (-t : EReal) * f (-v) := by
          simpa only [EReal.real_smul_def, EReal.coe_neg] using hpos'
        _ = (-t : EReal) * (-f v) := by simp [hnegv]
        _ = ((-t) * (-(f v).toReal) : Real) := by
              simp [hv_coe, EReal.coe_mul]
        _ = ((t * (f v).toReal : Real) : EReal) := by
              have : (-t) * (-(f v).toReal) = t * (f v).toReal := by ring
              simp [this]
        _ = (t : EReal) * f v := by
              simp [hv_coe, EReal.coe_mul]

/-- Oddness on a submodule yields additivity there. -/
lemma additive_on_L_of_neg {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f)
    {L : Submodule Real (Fin n → Real)}
    (hneg : ∀ x : L, f (-(x : (Fin n → Real))) = -f (x : (Fin n → Real))) :
    ∀ x y : L, f ((x + y : L) : (Fin n → Real)) =
      f (x : (Fin n → Real)) + f (y : (Fin n → Real)) := by
  intro x y
  have hsub := subadditive_of_posHom_proper (hpos := hpos) (hproper := hproper)
  have hxy_le :
      f ((x + y : L) : (Fin n → Real)) ≤
        f (x : (Fin n → Real)) + f (y : (Fin n → Real)) := by
    simpa using (hsub (x : (Fin n → Real)) (y : (Fin n → Real)))
  have hsubneg := hsub (-(x : (Fin n → Real))) (-(y : (Fin n → Real)))
  have hsubneg' :
      f (-( (x + y : L) : (Fin n → Real))) ≤
        f (-(x : (Fin n → Real))) + f (-(y : (Fin n → Real))) := by
    have hsumneg :
        (-(x : (Fin n → Real)) + -(y : (Fin n → Real))) =
          -((x + y : L) : (Fin n → Real)) := by
      simpa using (neg_add (x : (Fin n → Real)) (y : (Fin n → Real))).symm
    simpa [hsumneg] using hsubneg
  have hnegxy := hneg (x + y)
  have hnegx := hneg x
  have hnegy := hneg y
  have hineq :
      -f ((x + y : L) : (Fin n → Real)) ≤
        -f (x : (Fin n → Real)) + -f (y : (Fin n → Real)) := by
    have hsubneg'' := hsubneg'
    rw [hnegx, hnegy] at hsubneg''
    rw [hnegxy] at hsubneg''
    exact hsubneg''
  have hx_coe :
      ((f (x : (Fin n → Real))).toReal : EReal) = f (x : (Fin n → Real)) :=
    coe_toReal_of_neg_eq_neg (hproper := hproper) (hneg := hnegx)
  have hy_coe :
      ((f (y : (Fin n → Real))).toReal : EReal) = f (y : (Fin n → Real)) :=
    coe_toReal_of_neg_eq_neg (hproper := hproper) (hneg := hnegy)
  have hxy_coe :
      ((f ((x + y : L) : (Fin n → Real))).toReal : EReal) =
        f ((x + y : L) : (Fin n → Real)) :=
    coe_toReal_of_neg_eq_neg (hproper := hproper) (hneg := hnegxy)
  have hineq_real :
      -(f ((x + y : L) : (Fin n → Real))).toReal ≤
        -(f (x : (Fin n → Real))).toReal + -(f (y : (Fin n → Real))).toReal := by
    have hineq' :
        -((f ((x + y : L) : (Fin n → Real))).toReal : EReal) ≤
          -((f (x : (Fin n → Real))).toReal : EReal) +
            -((f (y : (Fin n → Real))).toReal : EReal) := by
      have hineq' := hineq
      rw [←hxy_coe, ←hx_coe, ←hy_coe] at hineq'
      exact hineq'
    have hineq'' :
        ((-(f ((x + y : L) : (Fin n → Real))).toReal : Real) : EReal) ≤
          (((-(f (x : (Fin n → Real))).toReal + -(f (y : (Fin n → Real))).toReal) :
              Real) : EReal) := by
      simpa [EReal.coe_neg, EReal.coe_add] using hineq'
    exact (EReal.coe_le_coe_iff).1 hineq''
  have hineq_real' :
      (f (x : (Fin n → Real))).toReal + (f (y : (Fin n → Real))).toReal ≤
        (f ((x + y : L) : (Fin n → Real))).toReal := by
    linarith
  have hineq_E :
      f (x : (Fin n → Real)) + f (y : (Fin n → Real)) ≤
        f ((x + y : L) : (Fin n → Real)) := by
    have hcoe :
        (((f (x : (Fin n → Real))).toReal +
            (f (y : (Fin n → Real))).toReal : Real) : EReal) ≤
          ((f ((x + y : L) : (Fin n → Real))).toReal : EReal) :=
      (EReal.coe_le_coe_iff).2 hineq_real'
    have hcoe' := hcoe
    rw [EReal.coe_add, hx_coe, hy_coe, hxy_coe] at hcoe'
    exact hcoe'
  exact le_antisymm hxy_le hineq_E

/-- Oddness on a submodule yields a linear map representing `f` there. -/
lemma linear_map_of_neg_on_L {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f)
    {L : Submodule Real (Fin n → Real)}
    (hneg : ∀ x : L, f (-(x : (Fin n → Real))) = -f (x : (Fin n → Real))) :
    ∃ g : L →ₗ[Real] Real, ∀ x : L,
      f (x : (Fin n → Real)) = (g x : EReal) := by
  classical
  have hadd := additive_on_L_of_neg (hpos := hpos) (hproper := hproper) hneg
  have hsmul :
      ∀ t : Real, ∀ x : L,
        f ((t • x : L) : (Fin n → Real)) =
          (t : EReal) * f (x : (Fin n → Real)) := by
    intro t x
    exact posHom_all_real_of_neg_vec (hpos := hpos) (hproper := hproper) (hneg x) t
  let g : L → Real := fun x => (f (x : (Fin n → Real))).toReal
  have hfin :
      ∀ x : L, f (x : (Fin n → Real)) ≠ (⊥ : EReal) ∧
        f (x : (Fin n → Real)) ≠ (⊤ : EReal) := by
    intro x
    refine ⟨hproper.2.2 (x : (Fin n → Real)) (by simp), ?_⟩
    exact ne_top_of_neg_eq_neg (hproper := hproper) (hneg := hneg x)
  have hcoe : ∀ x : L, (g x : EReal) = f (x : (Fin n → Real)) := by
    intro x
    have hx := hfin x
    simpa [g] using (EReal.coe_toReal (x := f (x : (Fin n → Real)))
      (hx := hx.2) (h'x := hx.1))
  refine ⟨
    { toFun := g
      map_add' := ?_
      map_smul' := ?_ }, ?_⟩
  · intro x y
    have hE :
        (g (x + y) : EReal) = (g x : EReal) + (g y : EReal) := by
      calc
        (g (x + y) : EReal) =
            f ((x + y : L) : (Fin n → Real)) := by
              simp [hcoe]
        _ = f (x : (Fin n → Real)) + f (y : (Fin n → Real)) := hadd x y
        _ = (g x : EReal) + (g y : EReal) := by
              simp [hcoe]
    have hE' :
        (g (x + y) : EReal) = ((g x + g y : Real) : EReal) := by
      simpa [EReal.coe_add] using hE
    exact (EReal.coe_eq_coe_iff).1 hE'
  · intro t x
    have hE :
        (g (t • x) : EReal) = (t : EReal) * (g x : EReal) := by
      calc
        (g (t • x) : EReal) =
            f ((t • x : L) : (Fin n → Real)) := by
              simp [hcoe]
        _ = (t : EReal) * f (x : (Fin n → Real)) := hsmul t x
        _ = (t : EReal) * (g x : EReal) := by simp [hcoe]
    have hE' :
        (g (t • x) : EReal) = ((t * g x : Real) : EReal) := by
      simpa [EReal.coe_mul] using hE
    have hE'' : g (t • x) = t * g x := (EReal.coe_eq_coe_iff).1 hE'
    simpa [smul_eq_mul] using hE''
  · intro x
    simp [hcoe]

/-- Subadditivity extends to finite sums for positively homogeneous proper convex functions. -/
lemma subadditive_finset_of_posHom_proper {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f)
    (hzero : f 0 = (0 : EReal))
    {ι : Type*} (s : Finset ι) (g : ι → Fin n → Real) :
    f (s.sum g) ≤ s.sum (fun i => f (g i)) := by
  classical
  refine Finset.induction_on s ?h0 ?hstep
  · simp [hzero]
  · intro a s ha hs
    have hsub := subadditive_of_posHom_proper (hpos := hpos) (hproper := hproper)
    have h' : f (g a + s.sum g) ≤ f (g a) + f (s.sum g) := hsub (g a) (s.sum g)
    have h'' : f (g a) + f (s.sum g) ≤ f (g a) + s.sum (fun i => f (g i)) :=
      add_le_add le_rfl hs
    have h''' : f (g a + s.sum g) ≤ f (g a) + s.sum (fun i => f (g i)) :=
      le_trans h' h''
    simpa [Finset.sum_insert, ha, add_comm, add_left_comm, add_assoc] using h'''

/-- Oddness on a basis implies oddness on all of the submodule. -/
lemma neg_on_L_of_basis_neg {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f)
    {L : Submodule Real (Fin n → Real)} {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Module.Basis ι Real L)
    (hnegb : ∀ i, f (-(b i : (Fin n → Real))) = -f (b i : (Fin n → Real))) :
    ∀ x : L, f (-(x : (Fin n → Real))) = -f (x : (Fin n → Real)) := by
  classical
  have hzero : f 0 = (0 : EReal) := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have hposall :=
      posHom_all_real_of_neg_vec (hpos := hpos) (hproper := hproper)
        (v := (b i0 : (Fin n → Real))) (hnegv := hnegb i0)
    have h0 := hposall 0
    simpa using h0
  intro x
  let c : ι → Real := fun i => b.repr x i
  let r : ι → Real := fun i => (f (b i : (Fin n → Real))).toReal
  have hbi_coe : ∀ i, f (b i : (Fin n → Real)) = ((r i : Real) : EReal) := by
    intro i
    simpa [r] using
      (coe_toReal_of_neg_eq_neg (hproper := hproper) (hneg := hnegb i)).symm
  have hterm :
      ∀ i t, f (t • (b i : (Fin n → Real))) = ((t * r i : Real) : EReal) := by
    intro i t
    have hposall :=
      posHom_all_real_of_neg_vec (hpos := hpos) (hproper := hproper) (hnegv := hnegb i)
    calc
      f (t • (b i : (Fin n → Real))) =
          (t : EReal) * f (b i : (Fin n → Real)) := hposall t
      _ = (t : EReal) * ((r i : Real) : EReal) := by simp [hbi_coe]
      _ = ((t * r i : Real) : EReal) := by simp [EReal.coe_mul]
  have hx_repr_L : (x : L) = ∑ i, c i • b i := by
    exact (b.sum_repr x).symm
  have hx_repr :
      (x : (Fin n → Real)) =
        Finset.univ.sum (fun i => c i • (b i : (Fin n → Real))) := by
    simpa using congrArg (fun y : L => (y : (Fin n → Real))) hx_repr_L
  have hneg_repr_L : (-x : L) = ∑ i, (-c i) • b i := by
    calc
      (-x : L) = -(∑ i, c i • b i) := by
        exact congrArg Neg.neg hx_repr_L
      _ = ∑ i, -(c i • b i) := by
        classical
        simp [Finset.sum_neg_distrib]
      _ = ∑ i, (-c i) • b i := by
        classical
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (neg_smul (c i) (b i)).symm
  have hneg_repr :
      (-(x : (Fin n → Real))) =
        Finset.univ.sum (fun i => (-c i) • (b i : (Fin n → Real))) := by
    simpa using congrArg (fun y : L => (y : (Fin n → Real))) hneg_repr_L
  have hsubsum :=
    subadditive_finset_of_posHom_proper (ι := ι) (hpos := hpos) (hproper := hproper)
      (hzero := hzero)
  have hx_le :
      f (x : (Fin n → Real)) ≤
        Finset.univ.sum (fun i => f (c i • (b i : (Fin n → Real)))) := by
    have h := hsubsum (s := (Finset.univ : Finset ι))
      (g := fun i => c i • (b i : (Fin n → Real)))
    rw [← hx_repr] at h
    exact h
  have hneg_le :
      f (-(x : (Fin n → Real))) ≤
        Finset.univ.sum (fun i => f ((-c i) • (b i : (Fin n → Real)))) := by
    have h := hsubsum (s := (Finset.univ : Finset ι))
      (g := fun i => (-c i) • (b i : (Fin n → Real)))
    rw [←hneg_repr] at h
    exact h
  have hsum_coe :
      Finset.univ.sum (fun i => f (c i • (b i : (Fin n → Real)))) =
        ((Finset.univ.sum (fun i => c i * r i) : Real) : EReal) := by
    calc
      Finset.univ.sum (fun i => f (c i • (b i : (Fin n → Real)))) =
          Finset.univ.sum (fun i => ((c i * r i : Real) : EReal)) := by
            simp [hterm]
      _ =
          ((Finset.univ.sum (fun i => c i * r i) : Real) : EReal) := by
            simpa using
              (ereal_sum_coe (s := (Finset.univ : Finset ι)) (r := fun i => c i * r i))
  have hsumneg_coe :
      Finset.univ.sum (fun i => f ((-c i) • (b i : (Fin n → Real)))) =
        ((Finset.univ.sum (fun i => (-c i) * r i) : Real) : EReal) := by
    calc
      Finset.univ.sum (fun i => f ((-c i) • (b i : (Fin n → Real)))) =
          Finset.univ.sum (fun i => (((-c i) * r i : Real) : EReal)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simpa using (hterm i (-c i))
      _ =
          ((Finset.univ.sum (fun i => (-c i) * r i) : Real) : EReal) := by
            simpa using
              (ereal_sum_coe (s := (Finset.univ : Finset ι)) (r := fun i => (-c i) * r i))
  have hneg_le' :
      f (-(x : (Fin n → Real))) ≤
        ((Finset.univ.sum (fun i => (-c i) * r i) : Real) : EReal) := by
    have hneg_le' := hneg_le
    rw [hsumneg_coe] at hneg_le'
    exact hneg_le'
  have hxbot : f (-(x : (Fin n → Real))) ≠ (⊥ : EReal) :=
    hproper.2.2 (-(x : (Fin n → Real))) (by simp)
  have hxtop : f (-(x : (Fin n → Real))) ≠ (⊤ : EReal) := by
    intro htop
    have htop_le :
        (⊤ : EReal) ≤ ((Finset.univ.sum (fun i => (-c i) * r i) : Real) : EReal) := by
      rw [←htop]
      exact hneg_le'
    exact (not_top_le_coe _ htop_le)
  have hneg_coe :
      (((f (-(x : (Fin n → Real)))).toReal : EReal)) =
        f (-(x : (Fin n → Real))) := by
    simpa using (EReal.coe_toReal (x := f (-(x : (Fin n → Real))))
      (hx := hxtop) (h'x := hxbot))
  have hneg_le_real :
      ((f (-(x : (Fin n → Real)))).toReal) ≤
        Finset.univ.sum (fun i => (-c i) * r i) := by
    have hneg_le_coe :
        (((f (-(x : (Fin n → Real)))).toReal : EReal)) ≤
          ((Finset.univ.sum (fun i => (-c i) * r i) : Real) : EReal) := by
      have hneg_le_coe := hneg_le'
      rw [hneg_coe.symm] at hneg_le_coe
      exact hneg_le_coe
    exact (EReal.coe_le_coe_iff).1 hneg_le_coe
  have hsumneg_real :
      Finset.univ.sum (fun i => (-c i) * r i) =
        - (Finset.univ.sum (fun i => c i * r i)) := by
    calc
      Finset.univ.sum (fun i => (-c i) * r i) =
          Finset.univ.sum (fun i => -(c i * r i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = - (Finset.univ.sum (fun i => c i * r i)) := by
            simp [Finset.sum_neg_distrib]
  have hsum_le_real :
      (Finset.univ.sum (fun i => c i * r i)) ≤
        - ((f (-(x : (Fin n → Real)))).toReal) := by
    have hneg_le_real' :
        ((f (-(x : (Fin n → Real)))).toReal) ≤
          - (Finset.univ.sum (fun i => c i * r i)) := by
      simpa [hsumneg_real] using hneg_le_real
    linarith
  have hsum_le_negfx :
      Finset.univ.sum (fun i => f (c i • (b i : (Fin n → Real)))) ≤
        -f (-(x : (Fin n → Real))) := by
    have hcoe :
        ((Finset.univ.sum (fun i => c i * r i) : Real) : EReal) ≤
          ((-((f (-(x : (Fin n → Real)))).toReal) : Real) : EReal) :=
      (EReal.coe_le_coe_iff).2 hsum_le_real
    simpa [hsum_coe.symm, hneg_coe, EReal.coe_neg] using hcoe
  have hx_le_neg :
      f (x : (Fin n → Real)) ≤ -f (-(x : (Fin n → Real))) :=
    le_trans hx_le hsum_le_negfx
  have hneg_ge :
      -f (-(x : (Fin n → Real))) ≤ f (x : (Fin n → Real)) := by
    have h := convexFunction_neg_ge_neg_of_posHom_proper (hpos := hpos) (hproper := hproper)
      (x := -(x : (Fin n → Real)))
    simpa using h
  have hfx :
      f (x : (Fin n → Real)) = -f (-(x : (Fin n → Real))) :=
    le_antisymm hx_le_neg hneg_ge
  have hfx' : f (-(x : (Fin n → Real))) = -f (x : (Fin n → Real)) := by
    have hfx_neg := congrArg Neg.neg hfx
    simpa [neg_neg] using hfx_neg.symm
  exact hfx'

/-- A positively homogeneous proper convex function `f` is linear on a
subspace `L` iff `f (-x) = -f x` for every `x ∈ L`. This is true if merely
`f (-b_i) = -f b_i` for all vectors in some basis `b_1, ..., b_m` for `L`. -/
theorem positivelyHomogeneous_properConvex_linear_on_submodule_iff_neg {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f)
    (hproper : ProperConvexFunctionOn (Set.univ) f)
    (L : Submodule Real (Fin n → Real)) :
    ((∃ g : L →ₗ[Real] Real, ∀ x : L, f (x : (Fin n → Real)) = (g x : EReal)) ↔
        (∀ x : L, f (-(x : (Fin n → Real))) = -f (x : (Fin n → Real))))
      ∧
    ((∃ (ι : Type*) (_ : Fintype ι) (_ : Nonempty ι) (b : Module.Basis ι Real L),
          (∀ i, f (-(b i : (Fin n → Real))) = -f (b i : (Fin n → Real)))) →
        (∃ g : L →ₗ[Real] Real, ∀ x : L, f (x : (Fin n → Real)) = (g x : EReal))) := by
  constructor
  · constructor
    · intro hlin x
      rcases hlin with ⟨g, hg⟩
      have hx : f (x : (Fin n → Real)) = (g x : EReal) := hg x
      have hnx : f (-(x : (Fin n → Real))) = (g (-x) : EReal) := hg (-x)
      have hneg : g (-x) = -g x := g.map_neg x
      calc
        f (-(x : (Fin n → Real))) = (g (-x) : EReal) := hnx
        _ = ((-g x : Real) : EReal) := by
              exact congrArg (fun r : Real => (r : EReal)) hneg
        _ = - (g x : EReal) := by simp [EReal.coe_neg]
        _ = -f (x : (Fin n → Real)) := by simp [hx]
    · intro hneg
      exact linear_map_of_neg_on_L (hpos := hpos) (hproper := hproper) hneg
  · intro hb
    rcases hb with ⟨ι, hfin, hnonempty, b, hnegb⟩
    classical
    have hnegL :
        ∀ x : L, f (-(x : (Fin n → Real))) = -f (x : (Fin n → Real)) :=
      @neg_on_L_of_basis_neg _ f hpos hproper L ι hfin hnonempty b hnegb
    exact linear_map_of_neg_on_L (hpos := hpos) (hproper := hproper) hnegL

/-- Positive homogeneity implies the epigraph is closed under positive scaling. -/
lemma epigraph_cone_of_posHom {n : Nat} {f : (Fin n → Real) → EReal}
    (hpos : PositivelyHomogeneous f) :
    ∀ t : Real, 0 < t →
      Set.image (fun p : (Fin n → Real) × Real => t • p) (epigraph (Set.univ) f) ⊆
        epigraph (Set.univ) f := by
  intro t ht p hp
  rcases hp with ⟨⟨x, μ⟩, hmem, rfl⟩
  have hμ : f x ≤ (μ : EReal) := (mem_epigraph_univ_iff).1 hmem
  have hmul : (t : EReal) * f x ≤ ((t * μ : Real) : EReal) :=
    ereal_mul_le_mul_of_pos_left (t := t) ht hμ
  have hle : f (t • x) ≤ ((t * μ : Real) : EReal) := by
    simpa only [hpos.map_smul_of_pos ht x, EReal.real_smul_def] using hmul
  have hmem' : (t • x, t * μ) ∈ epigraph (Set.univ) f :=
    (mem_epigraph_univ_iff).2 hle
  simpa [smul_eq_mul] using hmem'

/-- The cone property of the epigraph implies positive homogeneity. -/
lemma posHom_of_epigraph_cone {n : Nat} {f : (Fin n → Real) → EReal}
    (hcone : ∀ t : Real, 0 < t →
      Set.image (fun p : (Fin n → Real) × Real => t • p) (epigraph (Set.univ) f) ⊆
        epigraph (Set.univ) f) :
    PositivelyHomogeneous f := by
  intro x t ht
  rw [EReal.real_smul_def]
  have hscale (u : ℝ) (hu : 0 < u) {y : Fin n → ℝ} {r : ℝ}
      (hy : f y ≤ (r : EReal)) : f (u • y) ≤ ((u * r : ℝ) : EReal) := by
    have hmem : u • (y, r) ∈ epigraph Set.univ f :=
      hcone u hu ⟨(y, r), mem_epigraph_univ_iff.mpr hy, rfl⟩
    simpa only [Prod.smul_mk, smul_eq_mul] using mem_epigraph_univ_iff.mp hmem
  have hcancel : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
  have hbounds (r : ℝ) : f (t • x) ≤ ((t * r : ℝ) : EReal) ↔ f x ≤ (r : EReal) := by
    constructor
    · intro h
      simpa only [smul_smul, hcancel, one_smul, ← mul_assoc, one_mul] using
        hscale t⁻¹ (inv_pos.mpr ht) h
    · exact hscale t ht
  cases hx : f x using EReal.rec with
  | bot =>
      rw [EReal.coe_mul_bot_of_pos ht]
      apply ereal_eq_bot_of_le_all_coe
      intro r
      have h : f (t • x) ≤ ((t * (r / t) : ℝ) : EReal) :=
        (hbounds (r / t)).2 (by rw [hx]; exact bot_le)
      have heq : t * (r / t) = r := by field_simp
      rwa [heq] at h
  | coe r =>
      rw [← EReal.coe_mul]
      apply le_antisymm
      · exact (hbounds r).2 (by rw [hx])
      · by_contra! h
        obtain ⟨s, hfs, hsr⟩ := EReal.exists_between_coe_real h
        have heq : t * (s / t) = s := by field_simp
        have hxs := (hbounds (s / t)).1 (by simpa only [heq] using hfs.le)
        rw [hx, EReal.coe_le_coe_iff, le_div_iff₀ ht] at hxs
        rw [mul_comm r t] at hxs
        exact (not_le_of_gt (EReal.coe_lt_coe_iff.1 hsr)) hxs
  | top =>
      rw [EReal.coe_mul_top_of_pos ht]
      by_contra hne
      let r := (f (t • x)).toReal
      have heq : t * (r / t) = r := by field_simp
      have hb : f (t • x) ≤ ((t * (r / t) : ℝ) : EReal) := by
        rw [heq]
        exact EReal.le_coe_toReal hne
      have htop := (hbounds (r / t)).1 hb
      rw [hx] at htop
      exact not_top_le_coe _ htop

/-- An extended-real function is positively homogeneous exactly when its real-height
epigraph is closed under multiplication by strictly positive real scalars. -/
lemma positivelyHomogeneous_iff_epigraph_cone {n : Nat} (f : (Fin n → Real) → EReal) :
    PositivelyHomogeneous f ↔
      (∀ t : Real, 0 < t →
        Set.image (fun p : (Fin n → Real) × Real => t • p) (epigraph (Set.univ) f) ⊆
          epigraph (Set.univ) f) := by
  constructor
  · intro hpos
    exact epigraph_cone_of_posHom (f := f) hpos
  · intro hcone
    exact posHom_of_epigraph_cone (f := f) hcone
