/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import ReasLib.Analysis.Convex.SublinearGauge
public import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation.Scalar
public import ReasLib.Optimization.IntegerProgramming.GomoryJohnsonLifting
public import ReasLib.Optimization.IntegerProgramming.GomoryMixedInteger
public import ReasLib.Optimization.IntegerProgramming.InfiniteRelaxation.Scalar
import ReasLib.Optimization.IntegerProgramming.MixedInfiniteRelaxation.Minimality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar split lifting

For a rational shift `0 < f < 1`, the continuous Gomory coefficient is the
gauge of `[-f, 1 - f]`. Its minimum over integer translates is attained and
has a floor-and-ceiling formula that agrees with the integer Gomory coefficient.

The resulting periodic coefficient is subadditive and satisfies the group
symmetry identity. It is minimal valid for the pure integer infinite relaxation
and is the unique minimal lifting of the continuous coefficient.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.3.4.
-/

public section

noncomputable section

open ReasLib.Optimization.IntegerProgramming
  (gomoryContinuousFunction gomoryContinuousFunction_def
    gomoryIntegerFunction gomoryIntegerFunction_eq_fract)
open ContinuousInfiniteRelaxation.Scalar (shiftedUnitInterval)

namespace GomoryJohnsonLifting.Scalar

/-- The floor/ceiling coefficient for a rational shift `f` uses the fractional part of `r`
divided by `1 - f` up to the breakpoint `1 - f`, and the ceiling gap divided by `f`
above it. -/
@[expose] def splitLifting (f : ℚ) : ℝ → ℝ :=
  fun r ↦
    let u : ℝ := r - (Int.floor r : ℝ)
    if u ≤ 1 - (f : ℝ) then
      u / (1 - (f : ℝ))
    else
      ((Int.ceil r : ℝ) - r) / (f : ℝ)

/-- The split lifting evaluates by the floor/ceiling formula at every rational shift. -/
@[simp] theorem splitLifting_apply
    (f : ℚ)
    (r : ℝ) :
    splitLifting f r =
      let u : ℝ := r - (Int.floor r : ℝ)
      if u ≤ 1 - (f : ℝ) then
        u / (1 - (f : ℝ))
      else
        ((Int.ceil r : ℝ) - r) / (f : ℝ) :=
  rfl

/-- The maximum of the two signed Gomory slopes is sublinear for every rational shift. -/
lemma gomoryContinuousFunction_sublinear
    {f : ℚ} :
    (gomoryContinuousFunction (f : ℝ)).Sublinear := by
  have hleft : (fun r : ℝ ↦ r / (1 - (f : ℝ))).Subadditive := by
    intro r s
    dsimp
    ring_nf
    exact le_rfl
  have hright : (fun r : ℝ ↦ -r / (f : ℝ)).Subadditive := by
    intro r s
    dsimp
    ring_nf
    exact le_rfl
  refine ⟨hleft.max hright, ?_⟩
  intro r c hc
  -- Positive scalar multiplication distributes through both slopes and their maximum.
  rw [gomoryContinuousFunction_def, gomoryContinuousFunction_def]
  simp only [smul_eq_mul]
  have hleft_scale : c * r / (1 - (f : ℝ)) = c * (r / (1 - (f : ℝ))) := by
    ring
  have hright_scale : -(c * r) / (f : ℝ) = c * (-r / (f : ℝ)) := by
    ring
  rw [hleft_scale, hright_scale, ← mul_max_of_nonneg _ _ hc.le]

/-- For a rational shift `0 < f < 1`, the continuous Gomory coefficient is nonnegative everywhere. -/
lemma gomoryContinuousFunction_nonneg
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1)
    (r : ℝ) :
    0 ≤ gomoryContinuousFunction (f : ℝ) r := by
  have hf0_real : 0 < (f : ℝ) := by exact_mod_cast hf0
  have hgap : 0 < 1 - (f : ℝ) := by
    have hf1_real : (f : ℝ) < 1 := by exact_mod_cast hf1
    linarith
  rw [gomoryContinuousFunction_def]
  by_cases hr : 0 ≤ r
  · exact le_max_of_le_left (div_nonneg hr hgap.le)
  · exact le_max_of_le_right (div_nonneg (neg_nonneg.2 (le_of_not_ge hr)) hf0_real.le)

/-- For a rational shift `0 < f < 1`, the continuous Gomory coefficient equals the
Minkowski gauge of the translated unit interval `[-f, 1 - f]`. -/
theorem gomoryContinuousFunction_eq_gauge
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1) :
    gomoryContinuousFunction (f : ℝ) = gauge (shiftedUnitInterval (f : ℝ)) := by
  have hf0_real : 0 < (f : ℝ) := by exact_mod_cast hf0
  have hf1_real : (f : ℝ) < 1 := by exact_mod_cast hf1
  have hgap : 0 < 1 - (f : ℝ) := by linarith
  have hsublevel :
      {r : ℝ | gomoryContinuousFunction (f : ℝ) r ≤ 1} = shiftedUnitInterval (f : ℝ) := by
    ext r
    rw [Set.mem_ofPred_eq]
    rw [gomoryContinuousFunction_def, shiftedUnitInterval, max_le_iff]
    constructor
    · rintro ⟨hright, hleft⟩
      rw [div_le_iff₀ hgap] at hright
      rw [div_le_iff₀ hf0_real] at hleft
      constructor
      · linarith
      · linarith
    · rintro ⟨hleft, hright⟩
      constructor
      · rw [div_le_iff₀ hgap]
        linarith
      · rw [div_le_iff₀ hf0_real]
        linarith
  funext r
  rw [← hsublevel]
  exact ((gomoryContinuousFunction_sublinear (f := f)).positivelyHomogeneous.gauge_unit_sublevel_eq
    r (gomoryContinuousFunction_nonneg hf0 hf1 r)).symm

/-- When `f < 1`, the split lifting depends only on the fractional part of `r`.
In the upper branch the ceiling gap equals one minus that fractional part. -/
lemma splitLifting_eq_fract
    {f : ℚ}
    (hf1 : f < 1)
    (r : ℝ) :
    splitLifting f r =
      if Int.fract r ≤ 1 - (f : ℝ) then
        Int.fract r / (1 - (f : ℝ))
      else
        (1 - Int.fract r) / (f : ℝ) := by
  rw [splitLifting_apply]
  change (if Int.fract r ≤ 1 - (f : ℝ) then
      Int.fract r / (1 - (f : ℝ))
    else ((Int.ceil r : ℝ) - r) / (f : ℝ)) = _
  by_cases hu : Int.fract r ≤ 1 - (f : ℝ)
  · rw [ite_eq_left hu, ite_eq_left hu]
  · have hf1_real : (f : ℝ) < 1 := by exact_mod_cast hf1
    have hzero_le_gap : 0 ≤ 1 - (f : ℝ) := by linarith
    have hu_ne : Int.fract r ≠ 0 := by
      intro hu_zero
      rw [hu_zero] at hu
      exact hu hzero_le_gap
    -- In the right branch, the ceiling gap is the complement of the fractional part.
    rw [ite_eq_right hu, ite_eq_right hu, Int.ceil_sub_self_eq hu_ne]

/-- For `0 < f < 1`, the floor/ceiling coefficient equals the finite-cut Gomory integer
coefficient, the minimum of the two normalized fractional gaps. -/
theorem splitLifting_eq_gomoryIntegerFunction
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1)
    (r : ℝ) :
    splitLifting f r = gomoryIntegerFunction (f : ℝ) r := by
  have hf0_real : 0 < (f : ℝ) := by exact_mod_cast hf0
  have hf1_real : (f : ℝ) < 1 := by exact_mod_cast hf1
  have hgap : 0 < 1 - (f : ℝ) := sub_pos.mpr hf1_real
  rw [splitLifting_eq_fract hf1, gomoryIntegerFunction_eq_fract]
  by_cases h : Int.fract r ≤ 1 - (f : ℝ)
  · rw [ite_eq_left h]
    apply (min_eq_left ?_).symm
    rw [div_le_div_iff₀ hgap hf0_real]
    nlinarith
  · rw [ite_eq_right h]
    apply (min_eq_right ?_).symm
    rw [div_le_div_iff₀ hf0_real hgap]
    nlinarith [lt_of_not_ge h]

/-- For `0 < f < 1`, the split lifting at `r` attains the least continuous Gomory
coefficient among all integer translates of `r`. -/
lemma splitLifting_isLeast_integerTranslate
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1)
    (r : ℝ) :
    IsLeast
      (Set.range (fun z : ℤ ↦ gomoryContinuousFunction (f : ℝ) (r + (z : ℝ))))
      (splitLifting f r) := by
  have hf0_real : 0 < (f : ℝ) := by exact_mod_cast hf0
  have hf1_real : (f : ℝ) < 1 := by exact_mod_cast hf1
  have hgap : 0 < 1 - (f : ℝ) := by linarith
  have hu0 : 0 ≤ Int.fract r := Int.fract_nonneg r
  have hu1 : Int.fract r < 1 := Int.fract_lt_one r
  constructor
  · by_cases hu : Int.fract r ≤ 1 - (f : ℝ)
    · refine ⟨-Int.floor r, ?_⟩
      change gomoryContinuousFunction (f : ℝ) (r + ((-Int.floor r : ℤ) : ℝ)) =
        splitLifting f r
      have htranslate : r + ((-Int.floor r : ℤ) : ℝ) = Int.fract r := by
        rw [Int.cast_neg]
        rfl
      rw [htranslate, gomoryContinuousFunction_def,
        splitLifting_eq_fract hf1, ite_eq_left hu]
      apply max_eq_left
      exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu0) hf0_real.le).trans
        (div_nonneg hu0 hgap.le)
    · refine ⟨-Int.floor r - 1, ?_⟩
      change gomoryContinuousFunction (f : ℝ) (r + ((-Int.floor r - 1 : ℤ) : ℝ)) =
        splitLifting f r
      have htranslate :
          r + ((-Int.floor r - 1 : ℤ) : ℝ) = Int.fract r - 1 := by
        rw [Int.cast_sub, Int.cast_neg, Int.cast_one]
        unfold Int.fract
        ring
      rw [htranslate, gomoryContinuousFunction_def,
        splitLifting_eq_fract hf1, ite_eq_right hu]
      have hleft_nonpos : (Int.fract r - 1) / (1 - (f : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu1.le) hgap.le
      have hright_nonneg : 0 ≤ -(Int.fract r - 1) / (f : ℝ) :=
        div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr hu1.le)) hf0_real.le
      rw [max_eq_right (hleft_nonpos.trans hright_nonneg)]
      ring
  · intro t ht
    rcases ht with ⟨z, rfl⟩
    change splitLifting f r ≤ gomoryContinuousFunction (f : ℝ) (r + (z : ℝ))
    have hyfract : Int.fract (r + (z : ℝ)) = Int.fract r :=
      Int.fract_add_intCast r z
    have hydecomp :
        r + (z : ℝ) = Int.fract r + (Int.floor (r + (z : ℝ)) : ℝ) := by
      nth_rewrite 1 [← Int.fract_add_floor (r + (z : ℝ))]
      rw [hyfract]
    rw [splitLifting_eq_fract hf1, gomoryContinuousFunction_def]
    by_cases hu : Int.fract r ≤ 1 - (f : ℝ)
    · rw [ite_eq_left hu]
      by_cases hy : 0 ≤ r + (z : ℝ)
      · have hfloor_nonneg : 0 ≤ Int.floor (r + (z : ℝ)) :=
          Int.floor_nonneg.mpr hy
        have hfloor_nonneg_real :
            0 ≤ (Int.floor (r + (z : ℝ)) : ℝ) := by
          exact_mod_cast hfloor_nonneg
        have hu_le_y : Int.fract r ≤ r + (z : ℝ) := by linarith
        calc
          Int.fract r / (1 - (f : ℝ)) ≤
              (r + (z : ℝ)) / (1 - (f : ℝ)) :=
            (div_le_div_iff_of_pos_right hgap).2 hu_le_y
          _ ≤ max ((r + (z : ℝ)) / (1 - (f : ℝ)))
              (-(r + (z : ℝ)) / (f : ℝ)) := le_max_left _ _
      · have hy_neg : r + (z : ℝ) < 0 := lt_of_not_ge hy
        have hfloor_le : Int.floor (r + (z : ℝ)) ≤ -1 :=
          Int.floor_le_neg_one_iff.mpr hy_neg
        have hfloor_le_real :
            (Int.floor (r + (z : ℝ)) : ℝ) ≤ -1 := by
          exact_mod_cast hfloor_le
        have hcomp_le : 1 - Int.fract r ≤ -(r + (z : ℝ)) := by linarith
        have hbranch_le :
            Int.fract r / (1 - (f : ℝ)) ≤ (1 - Int.fract r) / (f : ℝ) := by
          rw [div_le_div_iff₀ hgap hf0_real]
          nlinarith
        calc
          Int.fract r / (1 - (f : ℝ)) ≤
              (1 - Int.fract r) / (f : ℝ) := hbranch_le
          _ ≤ -(r + (z : ℝ)) / (f : ℝ) := by
            rw [div_le_div_iff_of_pos_right hf0_real]
            exact hcomp_le
          _ ≤ max ((r + (z : ℝ)) / (1 - (f : ℝ)))
              (-(r + (z : ℝ)) / (f : ℝ)) := le_max_right _ _
    · rw [ite_eq_right hu]
      by_cases hy : 0 ≤ r + (z : ℝ)
      · have hfloor_nonneg : 0 ≤ Int.floor (r + (z : ℝ)) :=
          Int.floor_nonneg.mpr hy
        have hfloor_nonneg_real :
            0 ≤ (Int.floor (r + (z : ℝ)) : ℝ) := by
          exact_mod_cast hfloor_nonneg
        have hu_le_y : Int.fract r ≤ r + (z : ℝ) := by linarith
        have hbranch_le :
            (1 - Int.fract r) / (f : ℝ) ≤
              Int.fract r / (1 - (f : ℝ)) := by
          rw [div_le_div_iff₀ hf0_real hgap]
          nlinarith [lt_of_not_ge hu]
        calc
          (1 - Int.fract r) / (f : ℝ) ≤
              Int.fract r / (1 - (f : ℝ)) := hbranch_le
          _ ≤ (r + (z : ℝ)) / (1 - (f : ℝ)) :=
            (div_le_div_iff_of_pos_right hgap).2 hu_le_y
          _ ≤ max ((r + (z : ℝ)) / (1 - (f : ℝ)))
              (-(r + (z : ℝ)) / (f : ℝ)) := le_max_left _ _
      · have hy_neg : r + (z : ℝ) < 0 := lt_of_not_ge hy
        have hfloor_le : Int.floor (r + (z : ℝ)) ≤ -1 :=
          Int.floor_le_neg_one_iff.mpr hy_neg
        have hfloor_le_real :
            (Int.floor (r + (z : ℝ)) : ℝ) ≤ -1 := by
          exact_mod_cast hfloor_le
        have hcomp_le : 1 - Int.fract r ≤ -(r + (z : ℝ)) := by linarith
        calc
          (1 - Int.fract r) / (f : ℝ) ≤ -(r + (z : ℝ)) / (f : ℝ) := by
            rw [div_le_div_iff_of_pos_right hf0_real]
            exact hcomp_le
          _ ≤ max ((r + (z : ℝ)) / (1 - (f : ℝ)))
              (-(r + (z : ℝ)) / (f : ℝ)) := le_max_right _ _

/-- For `0 < f < 1`, the split lifting is bounded above by the continuous Gomory
coefficient at the zero translate. -/
lemma splitLifting_le_gomoryContinuousFunction
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1)
    (r : ℝ) :
    splitLifting f r ≤ gomoryContinuousFunction (f : ℝ) r := by
  -- Specialize the least-value property to the zero integer translate.
  apply (splitLifting_isLeast_integerTranslate hf0 hf1 r).2
  refine ⟨0, ?_⟩
  norm_num

/-- For `0 < f < 1`, the split lifting is subadditive by attainment on integer
translates and sublinearity of the continuous coefficient. -/
lemma splitLifting_subadditive
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1) :
    (splitLifting f).Subadditive := by
  intro r s
  rcases (splitLifting_isLeast_integerTranslate hf0 hf1 r).1 with ⟨zr, hzr⟩
  rcases (splitLifting_isLeast_integerTranslate hf0 hf1 s).1 with ⟨zs, hzs⟩
  change gomoryContinuousFunction (f : ℝ) (r + (zr : ℝ)) = splitLifting f r at hzr
  change gomoryContinuousFunction (f : ℝ) (s + (zs : ℝ)) = splitLifting f s at hzs
  have hsum_mem :
      gomoryContinuousFunction (f : ℝ) ((r + s) + ((zr + zs : ℤ) : ℝ)) ∈
        Set.range (fun z : ℤ ↦ gomoryContinuousFunction (f : ℝ) ((r + s) + (z : ℝ))) :=
    ⟨zr + zs, rfl⟩
  have hleast :=
    (splitLifting_isLeast_integerTranslate hf0 hf1 (r + s)).2 hsum_mem
  have harg :
      (r + s) + ((zr + zs : ℤ) : ℝ) = (r + (zr : ℝ)) + (s + (zs : ℝ)) := by
    push_cast
    ring
  calc
    splitLifting f (r + s) ≤
        gomoryContinuousFunction (f : ℝ) ((r + s) + ((zr + zs : ℤ) : ℝ)) := hleast
    _ = gomoryContinuousFunction (f : ℝ) ((r + (zr : ℝ)) + (s + (zs : ℝ))) := congrArg _ harg
    _ ≤ gomoryContinuousFunction (f : ℝ) (r + (zr : ℝ)) +
        gomoryContinuousFunction (f : ℝ) (s + (zs : ℝ)) :=
      gomoryContinuousFunction_sublinear.1 _ _
    _ = splitLifting f r + splitLifting f s := by rw [hzr, hzs]

/-- When `f < 1`, the split lifting is invariant under every integer translation. -/
lemma splitLifting_add_intCast
    {f : ℚ}
    (hf1 : f < 1)
    (r : ℝ)
    (z : ℤ) :
    splitLifting f (r + (z : ℝ)) = splitLifting f r := by
  -- Both sides reduce to the same branch because integer translation preserves fractional part.
  rw [splitLifting_eq_fract hf1, splitLifting_eq_fract hf1,
    Int.fract_add_intCast]

/-- For `0 < f < 1`, the split lifting values at `r` and `-f - r` sum to one. -/
lemma splitLifting_symmetry
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1)
    (r : ℝ) :
    splitLifting f r + splitLifting f (-(f : ℝ) - r) = 1 := by
  have hf0_real : 0 < (f : ℝ) := by exact_mod_cast hf0
  have hf1_real : (f : ℝ) < 1 := by exact_mod_cast hf1
  have hgap : 0 < 1 - (f : ℝ) := by linarith
  have hu0 : 0 ≤ Int.fract r := Int.fract_nonneg r
  have hu1 : Int.fract r < 1 := Int.fract_lt_one r
  rw [splitLifting_eq_fract hf1, splitLifting_eq_fract hf1]
  by_cases hu : Int.fract r ≤ 1 - (f : ℝ)
  · have hmate_nonneg : 0 ≤ 1 - (f : ℝ) - Int.fract r := by linarith
    have hmate_lt_one : 1 - (f : ℝ) - Int.fract r < 1 := by linarith
    have hfract_mate :
        Int.fract (-(f : ℝ) - r) = 1 - (f : ℝ) - Int.fract r := by
      rw [Int.fract_eq_iff]
      refine ⟨hmate_nonneg, hmate_lt_one, -Int.floor r - 1, ?_⟩
      rw [Int.cast_sub, Int.cast_neg, Int.cast_one]
      linarith [Int.fract_add_floor r]
    have hmate_left : 1 - (f : ℝ) - Int.fract r ≤ 1 - (f : ℝ) := by
      linarith
    rw [ite_eq_left hu, hfract_mate, ite_eq_left hmate_left]
    field_simp [hgap.ne']
    ring
  · have hu_strict : 1 - (f : ℝ) < Int.fract r := lt_of_not_ge hu
    have hmate_nonneg : 0 ≤ 2 - (f : ℝ) - Int.fract r := by linarith
    have hmate_lt_one : 2 - (f : ℝ) - Int.fract r < 1 := by linarith
    have hfract_mate :
        Int.fract (-(f : ℝ) - r) = 2 - (f : ℝ) - Int.fract r := by
      rw [Int.fract_eq_iff]
      refine ⟨hmate_nonneg, hmate_lt_one, -Int.floor r - 2, ?_⟩
      rw [Int.cast_sub, Int.cast_neg, Int.cast_ofNat]
      linarith [Int.fract_add_floor r]
    have hmate_not_left : ¬2 - (f : ℝ) - Int.fract r ≤ 1 - (f : ℝ) := by
      linarith
    rw [ite_eq_right hu, hfract_mate, ite_eq_right hmate_not_left]
    field_simp [hf0_real.ne']
    ring

/-- For `0 < f < 1`, the floor/ceiling coefficient equals the scalar trivial lifting
of the continuous Gomory coefficient. -/
theorem splitLifting_eq_trivialLifting
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1) :
    splitLifting f = trivial_lifting_on_R (gomoryContinuousFunction (f : ℝ)) := by
  funext r
  rw [trivial_lifting_on_R_apply, trivial_lifting_apply]
  have hrange :
      Set.range (fun w : Fin 1 → ℤ ↦
        (fun s : Fin 1 → ℝ ↦ gomoryContinuousFunction (f : ℝ) (s 0))
          (fun i ↦ (fun _ : Fin 1 ↦ r) i + (w i : ℝ))) =
        Set.range (fun z : ℤ ↦ gomoryContinuousFunction (f : ℝ) (r + (z : ℝ))) := by
    ext a
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w 0, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨fun _ ↦ z, rfl⟩
  -- The vector translate range is the scalar orbit whose least element was computed above.
  rw [hrange]
  exact (splitLifting_isLeast_integerTranslate hf0 hf1 r).csInf_eq.symm

/-- For `0 < f < 1`, the split lifting is minimal valid for the scalar pure-integer
infinite relaxation at shift `f`. -/
theorem splitLifting_isMinimalValid
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1) :
    pure_integer_minimal_valid_function_on_R (f : ℝ) (splitLifting f) := by
  have hf0_real : 0 < (f : ℝ) := by exact_mod_cast hf0
  have hf1_real : (f : ℝ) < 1 := by exact_mod_cast hf1
  have hgap : 0 < 1 - (f : ℝ) := by linarith
  change pure_integer_minimal_valid_function (fun _ : Fin 1 ↦ (f : ℝ))
    (fun r : Fin 1 → ℝ ↦ splitLifting f (r 0))
  refine pure_integer_minimal_valid_function.of_subadditive_periodic_symmetry
    ?_ ?_ ?_ ?_ ?_
  · intro r
    rw [splitLifting_eq_fract hf1]
    by_cases hu : Int.fract (r 0) ≤ 1 - (f : ℝ)
    · rw [ite_eq_left hu]
      exact div_nonneg (Int.fract_nonneg _) hgap.le
    · rw [ite_eq_right hu]
      exact div_nonneg (sub_nonneg.mpr (Int.fract_lt_one _).le) hf0_real.le
  · -- The origin is in the first branch and has value zero.
    rw [splitLifting_eq_fract hf1]
    simp [hgap.le]
  · intro r s
    simpa using splitLifting_subadditive hf0 hf1 (r 0) (s 0)
  · intro r w
    exact (splitLifting_add_intCast hf1 (r 0) (w 0)).symm
  · intro r
    simpa using splitLifting_symmetry hf0 hf1 (r 0)

/-- The split lifting is minimal valid for the scalar pure-integer infinite relaxation
at shift `f` when `0 < f` and `f < 1` are available as facts. -/
instance instIsMinimalValidSplitLifting
    {f : ℚ} [Fact (0 < f)] [Fact (f < 1)] :
    pure_integer_minimal_valid_function_on_R (f : ℝ) (splitLifting f) :=
  splitLifting_isMinimalValid
    ‹Fact (0 < f)›.out ‹Fact (f < 1)›.out

/-- For `0 < f < 1`, the split lifting is a minimal lifting of the scalar
continuous Gomory coefficient at shift `f`. -/
theorem splitLifting_isMinimalLifting
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1) :
    IsMinimalLiftingOfOnR (f : ℝ) (splitLifting f) (gomoryContinuousFunction (f : ℝ)) := by
  have hbar_min := splitLifting_isMinimalValid hf0 hf1
  have hbar_valid :
      pure_integer_valid_function (fun _ : Fin 1 ↦ (f : ℝ))
        (fun r : Fin 1 → ℝ ↦ splitLifting f (r 0)) :=
    { nonneg := hbar_min.nonneg
      one_le_sum := hbar_min.one_le_sum }
  have hpsi_sublinear :
      (fun r : Fin 1 → ℝ ↦ gomoryContinuousFunction (f : ℝ) (r 0)).Sublinear := by
    refine ⟨?_, ?_⟩
    · intro r s
      simpa using gomoryContinuousFunction_sublinear.1 (r 0) (s 0)
    · intro r c hc
      simpa using gomoryContinuousFunction_sublinear.2 (r 0) c hc
  have hvalid :
      IsValidGomoryJohnsonPair (fun _ : Fin 1 ↦ (f : ℝ))
        (fun r : Fin 1 → ℝ ↦ splitLifting f (r 0))
        (fun r : Fin 1 → ℝ ↦ gomoryContinuousFunction (f : ℝ) (r 0)) :=
    IsValidGomoryJohnsonPair.of_pure_valid_sublinear_le
      hbar_valid hpsi_sublinear (fun r ↦ splitLifting_le_gomoryContinuousFunction hf0 hf1 (r 0))
  refine
    { toIsValidGomoryJohnsonPair := hvalid
      eq_of_le := ?_ }
  intro π' hπ' hle
  exact hbar_min.eq_of_le hπ'.toPureIntegerValidFunction hle

/-- The split lifting is a minimal lifting of the continuous Gomory coefficient
when `0 < f` and `f < 1` are available as facts. -/
instance instIsMinimalLiftingSplitLifting
    {f : ℚ} [Fact (0 < f)] [Fact (f < 1)] :
    IsMinimalLiftingOfOnR (f : ℝ) (splitLifting f) (gomoryContinuousFunction (f : ℝ)) :=
  splitLifting_isMinimalLifting
    ‹Fact (0 < f)›.out ‹Fact (f < 1)›.out

/-- For `0 < f < 1`, every scalar minimal lifting of the continuous Gomory
coefficient at shift `f` equals the split lifting. -/
theorem eq_splitLifting_of_isMinimalLifting
    {f : ℚ}
    (hf0 : 0 < f)
    (hf1 : f < 1)
    {π : ℝ → ℝ}
    (hπ : IsMinimalLiftingOfOnR (f : ℝ) π (gomoryContinuousFunction (f : ℝ))) :
    π = splitLifting f := by
  have hvector_le :=
    minimal_lifting_le_trivial_lifting
      (fun _ : Fin 1 ↦ (f : ℝ))
      (fun r : Fin 1 → ℝ ↦ gomoryContinuousFunction (f : ℝ) (r 0))
      (fun r : Fin 1 → ℝ ↦ π (r 0)) hπ
  have hle : ∀ r : ℝ, π r ≤ splitLifting f r := by
    intro r
    have hr := hvector_le (fun _ : Fin 1 ↦ r)
    rw [← trivial_lifting_on_R_apply] at hr
    calc
      π r ≤ trivial_lifting_on_R (gomoryContinuousFunction (f : ℝ)) r := hr
      _ = splitLifting f r := by
        exact congrFun (splitLifting_eq_trivialLifting hf0 hf1).symm r
  -- Minimality of the split lifting turns the pointwise upper bound into equality.
  exact isMinimalLiftingOfOnR_eq_of_le
    (splitLifting_isMinimalLifting hf0 hf1)
    hπ.toIsValidGomoryJohnsonPair hle

end GomoryJohnsonLifting.Scalar
