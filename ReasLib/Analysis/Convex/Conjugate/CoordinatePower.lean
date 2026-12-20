/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.Homogeneity
import ReasLib.Analysis.Convex.Conjugate.Power
import ReasLib.Data.Real.Sign
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fenchel conjugates of sums of coordinate powers

For `p > 1`, the normalized sum `(1 / p) * ∑ i, |x i| ^ p` is closed,
proper convex, and positively homogeneous of degree `p`. Its Fenchel
conjugate is the same normalized sum with the Hölder conjugate exponent
`q`. Young's inequality gives the upper bound, and signed coordinate powers
attain it.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped BigOperators Matrix

namespace ERealConvex

/-- Triangle inequality for affine combinations. -/
private lemma abs_affineCombination_le (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : 0 ≤ 1 - t) :
    |(1 - t) * a + t * b| ≤ (1 - t) * |a| + t * |b| := by
  calc
    |(1 - t) * a + t * b| ≤ |(1 - t) * a| + |t * b| := by
      simpa using (abs_add_le ((1 - t) * a) (t * b))
    _ = |1 - t| * |a| + |t| * |b| := by
      simp [abs_mul]
    _ = (1 - t) * |a| + t * |b| := by
      simp [abs_of_nonneg ht1, abs_of_nonneg ht0]

/-- Convexity inequality for `|·|^p` with `p ≥ 1`. -/
private lemma abs_rpow_affineCombination_le {p : ℝ} (hp : 1 ≤ p) (a b t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : 0 ≤ 1 - t) :
    Real.rpow (|((1 - t) * a + t * b)|) p ≤
      (1 - t) * Real.rpow (|a|) p + t * Real.rpow (|b|) p := by
  have hcombo : |(1 - t) * a + t * b| ≤ (1 - t) * |a| + t * |b| :=
    abs_affineCombination_le a b t ht0 ht1
  have hnonneg : 0 ≤ |(1 - t) * a + t * b| := abs_nonneg _
  have hp0 : 0 ≤ p := by linarith
  have hmono :
      Real.rpow (|((1 - t) * a + t * b)|) p ≤
        Real.rpow ((1 - t) * |a| + t * |b|) p :=
    Real.rpow_le_rpow hnonneg hcombo hp0
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp
  have hconv' :
      ((1 - t) * |a| + t * |b|) ^ p ≤ (1 - t) * |a| ^ p + t * |b| ^ p := by
    have hx : |a| ∈ Set.Ici (0 : ℝ) := abs_nonneg a
    have hy : |b| ∈ Set.Ici (0 : ℝ) := abs_nonneg b
    have h :=
      (hconv.2) (x := |a|) hx (y := |b|) hy (a := (1 : ℝ) - t) (b := t) ht1 ht0 (by ring)
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using h
  exact le_trans hmono (by simpa using hconv')

/-- Convexity of the `(1/p) * ∑ |xᵢ|^p` function. -/
private lemma convexFunction_coordinatePower {n : ℕ} {p : ℝ} (hp : 1 < p) :
    ConvexFunction (fun x : Fin n → ℝ =>
      (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal)) := by
  classical
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)),
        (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal) ≠ ⊥ := by
    intro x hx
    simpa using
      (EReal.coe_ne_bot ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p))
  have hconv_on :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x : Fin n → ℝ =>
          (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal)) := by
    refine
      (convexFunctionOn_iff_segment_inequality
          (C := (Set.univ : Set (Fin n → ℝ)))
          (f := fun x : Fin n → ℝ =>
            (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal))
          (hC := by simpa using (convex_univ : Convex ℝ (Set.univ : Set (Fin n → ℝ))))
          (hnotbot := hnotbot)).2 ?_
    intro x hx y hy t ht0 ht1
    have ht0' : 0 ≤ t := le_of_lt ht0
    have ht1' : 0 ≤ 1 - t := by linarith
    have hp1 : 1 ≤ p := by linarith
    let g : (Fin n → ℝ) → ℝ :=
      fun x => (1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p
    have hsum :
        ∑ i : Fin n, Real.rpow (|((1 - t) * x i + t * y i)|) p ≤
          (1 - t) * ∑ i : Fin n, Real.rpow (|x i|) p +
            t * ∑ i : Fin n, Real.rpow (|y i|) p := by
      have hterm :
          ∀ i : Fin n,
            Real.rpow (|((1 - t) * x i + t * y i)|) p ≤
              (1 - t) * Real.rpow (|x i|) p + t * Real.rpow (|y i|) p := by
        intro i
        exact abs_rpow_affineCombination_le (p := p) hp1 (a := x i) (b := y i) (t := t) ht0' ht1'
      calc
        ∑ i : Fin n, Real.rpow (|((1 - t) * x i + t * y i)|) p
            ≤ ∑ i : Fin n,
                ((1 - t) * Real.rpow (|x i|) p + t * Real.rpow (|y i|) p) := by
              exact Finset.sum_le_sum (fun i hi => hterm i)
        _ = (1 - t) * ∑ i : Fin n, Real.rpow (|x i|) p +
              t * ∑ i : Fin n, Real.rpow (|y i|) p := by
              have hxsum :
                  ∑ i : Fin n, (1 - t) * Real.rpow (|x i|) p =
                    (1 - t) * ∑ i : Fin n, Real.rpow (|x i|) p := by
                symm
                exact (Finset.mul_sum (a := 1 - t) (s := Finset.univ)
                  (f := fun i => Real.rpow (|x i|) p))
              have hysum :
                  ∑ i : Fin n, t * Real.rpow (|y i|) p =
                    t * ∑ i : Fin n, Real.rpow (|y i|) p := by
                symm
                exact (Finset.mul_sum (a := t) (s := Finset.univ)
                  (f := fun i => Real.rpow (|y i|) p))
              calc
                ∑ i : Fin n,
                    ((1 - t) * Real.rpow (|x i|) p + t * Real.rpow (|y i|) p) =
                    ∑ i : Fin n, (1 - t) * Real.rpow (|x i|) p +
                      ∑ i : Fin n, t * Real.rpow (|y i|) p := by
                  simp [Finset.sum_add_distrib]
                _ = (1 - t) * ∑ i : Fin n, Real.rpow (|x i|) p +
                      t * ∑ i : Fin n, Real.rpow (|y i|) p := by
                  rw [hxsum, hysum]
    have hp_pos : 0 < p := by linarith
    have hcoeff_nonneg : 0 ≤ (1 / p : ℝ) := by exact le_of_lt (one_div_pos.mpr hp_pos)
    have hsum_scaled :
        (1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|((1 - t) * x i + t * y i)|) p ≤
          (1 / p : ℝ) *
            ((1 - t) * ∑ i : Fin n, Real.rpow (|x i|) p +
              t * ∑ i : Fin n, Real.rpow (|y i|) p) :=
      mul_le_mul_of_nonneg_left hsum hcoeff_nonneg
    have hsum_scaled' :
        (1 / p : ℝ) *
            ((1 - t) * ∑ i : Fin n, Real.rpow (|x i|) p +
              t * ∑ i : Fin n, Real.rpow (|y i|) p) =
          (1 - t) * ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) +
            t * ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|y i|) p) := by
      ring
    have hreal :
        g ((1 - t) • x + t • y) ≤ (1 - t) * g x + t * g y := by
      have hreal' :
          (1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|((1 - t) * x i + t * y i)|) p ≤
            (1 - t) * ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) +
              t * ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|y i|) p) := by
        calc
          (1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|((1 - t) * x i + t * y i)|) p ≤
              (1 / p : ℝ) *
                ((1 - t) * ∑ i : Fin n, Real.rpow (|x i|) p +
                  t * ∑ i : Fin n, Real.rpow (|y i|) p) := hsum_scaled
          _ = (1 - t) * ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) +
                t * ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|y i|) p) := hsum_scaled'
      simpa [g, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hreal'
    have hrealE :
        (g ((1 - t) • x + t • y) : EReal) ≤
          (((1 - t) * g x + t * g y : ℝ) : EReal) := by
      exact_mod_cast hreal
    simpa [g, Pi.smul_apply, Pi.add_apply, smul_eq_mul, EReal.coe_add, EReal.coe_mul] using hrealE
  simpa [ConvexFunction] using hconv_on

/-- Lower semicontinuity of the `(1/p) * ∑ |xᵢ|^p` function. -/
private lemma lowerSemicontinuous_coordinatePower {n : ℕ} {p : ℝ} (hp : 1 < p) :
    LowerSemicontinuous (fun x : Fin n → ℝ =>
      (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal)) := by
  have hp0 : 0 ≤ p := by linarith
  have hcont_sum :
      Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, Real.rpow (|x i|) p) := by
    classical
    refine continuous_finsetSum (s := Finset.univ) ?_
    intro i hi
    have hcont_abs : Continuous (fun x : Fin n → ℝ => |x i|) :=
      continuous_abs.comp (continuous_apply i)
    have hcont_rpow : Continuous (fun x : Fin n → ℝ => (|x i|) ^ p) := by
      refine hcont_abs.rpow_const ?_
      intro x
      exact Or.inr hp0
    simpa using hcont_rpow
  have hcont_real :
      Continuous (fun x : Fin n → ℝ =>
        (1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) := by
    exact continuous_const.mul hcont_sum
  have hcont :
      Continuous (fun x : Fin n → ℝ =>
        (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal)) :=
    continuous_coe_real_ereal.comp hcont_real
  exact hcont.lowerSemicontinuous

/-- For every real exponent `p`, the extended-real coercion of the normalized coordinate
sum `(1/p) * ∑ i, |x i| ^ p` is positively homogeneous of degree `p`. -/
theorem posHomogeneous_coordinatePower {n : ℕ} {p : ℝ} :
    PositivelyHomogeneousOfDegree (n := n) p (fun x : Fin n → ℝ =>
      (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal)) := by
  intro x t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hterm :
      ∀ i : Fin n,
        Real.rpow (|t * x i|) p = Real.rpow t p * Real.rpow (|x i|) p := by
    intro i
    have hx0 : 0 ≤ |x i| := abs_nonneg _
    calc
      Real.rpow (|t * x i|) p = Real.rpow (|t| * |x i|) p := by
        simp [abs_mul]
      _ = Real.rpow (t * |x i|) p := by
        simp [abs_of_pos ht]
      _ = Real.rpow t p * Real.rpow (|x i|) p := by
        simpa using (Real.mul_rpow (x := t) (y := |x i|) (z := p) ht0 hx0)
  have hsum :
      ∑ i : Fin n, Real.rpow (|t * x i|) p =
        Real.rpow t p * ∑ i : Fin n, Real.rpow (|x i|) p := by
    classical
    calc
      ∑ i : Fin n, Real.rpow (|t * x i|) p =
          ∑ i : Fin n, Real.rpow t p * Real.rpow (|x i|) p := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simpa using hterm i
      _ = Real.rpow t p * ∑ i : Fin n, Real.rpow (|x i|) p := by
        symm
        exact (Finset.mul_sum (a := Real.rpow t p) (s := Finset.univ)
          (f := fun i => Real.rpow (|x i|) p))
  have hmul :
      (1 / p : ℝ) * (Real.rpow t p * ∑ i : Fin n, Real.rpow (|x i|) p) =
        Real.rpow t p * ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) := by
    ring
  calc
    (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|(t • x) i|) p) : EReal) =
        (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|t * x i|) p) : EReal) := by
      simp [Pi.smul_apply, smul_eq_mul]
    _ = ((Real.rpow t p : ℝ) : EReal) *
          (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal) := by
      have hreal :
          (1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|t * x i|) p =
            Real.rpow t p * ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) := by
        calc
          (1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|t * x i|) p =
              (1 / p : ℝ) * (Real.rpow t p * ∑ i : Fin n, Real.rpow (|x i|) p) := by
            rw [hsum]
          _ = Real.rpow t p * ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) := hmul
      exact_mod_cast hreal
    _ = ((Real.rpow t p : ℝ) : EReal) *
          (fun x : Fin n → ℝ =>
            (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal)) x := by
      rfl

/-- For `p > 1`, the normalized sum `(1/p) * ∑ i, |x i| ^ p`, coerced to `EReal`,
is closed and proper convex on the whole finite coordinate space and is positively
homogeneous of degree `p`. -/
theorem closedProperConvex_posHomogeneous_coordinatePower {n : ℕ} {p : ℝ} (hp : 1 < p) :
    let f : (Fin n → ℝ) → EReal :=
      fun x => (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal)
    ERealFunction.ClosedConvexFunction f ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
        PositivelyHomogeneousOfDegree (n := n) p f := by
  classical
  dsimp
  set f : (Fin n → ℝ) → EReal :=
    fun x => (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal) with hf
  have hconv : ConvexFunction f := by
    simpa [hf] using (convexFunction_coordinatePower (n := n) (p := p) hp)
  have hls : LowerSemicontinuous f := by
    simpa [hf] using (lowerSemicontinuous_coordinatePower (n := n) (p := p) hp)
  have hhom : PositivelyHomogeneousOfDegree (n := n) p f := by
    simpa [hf] using (posHomogeneous_coordinatePower (n := n) (p := p))
  have hclosed : ERealFunction.ClosedConvexFunction f := ⟨hconv, hls⟩
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
    have hconv_on : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
      simpa [ConvexFunction] using hconv
    have hnotbot : ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), f x ≠ ⊥ := by
      intro x hx
      simpa [hf] using
        (EReal.coe_ne_bot ((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p))
    have hpne : p ≠ 0 := by linarith
    have hzero : f 0 = 0 := by
      simp [hf, hpne, Real.zero_rpow]
    have hmem : (0, 0) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
      refine (mem_epigraph_univ_iff (f := f) (x := 0) (μ := 0)).2 ?_
      simp [hzero]
    have hne : Set.Nonempty (epigraph (Set.univ : Set (Fin n → ℝ)) f) := ⟨(0, 0), hmem⟩
    exact ⟨hconv_on, hne, hnotbot⟩
  exact ⟨hclosed, hproper, hhom⟩

/-- Conjugate-exponent data from `1 / p + 1 / q = 1`. -/
private lemma holderConjugate_of_one_div_add_one_div_eq_one {p q : ℝ} (hp : 1 < p) (hpq : (1 / p) + (1 / q) = 1) :
    p.HolderConjugate q := by
  refine (Real.holderConjugate_iff).2 ?_
  refine ⟨hp, ?_⟩
  simpa [one_div] using hpq

/-- Coordinatewise Young bounds summed over `Fin n`. -/
private lemma coordinatePower_objective_le {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (xStar x : Fin n → ℝ) :
    (∑ i : Fin n, x i * xStar i) - (1 / p) * ∑ i : Fin n, Real.rpow (|x i|) p ≤
      (1 / q) * ∑ i : Fin n, Real.rpow (|xStar i|) q := by
  classical
  have hterm :
      ∀ i : Fin n,
        x i * xStar i - (1 / p) * Real.rpow (|x i|) p ≤ (1 / q) * Real.rpow (|xStar i|) q := by
    intro i
    change x i * xStar i - (1 / p) * |x i| ^ p ≤ (1 / q) * |xStar i| ^ q
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using
      (powerAbsoluteObjective_le_conjugateValue (x := x i) (y := xStar i) hpq)
  have hsum :
      ∑ i : Fin n, (x i * xStar i - (1 / p) * Real.rpow (|x i|) p) ≤
        ∑ i : Fin n, (1 / q) * Real.rpow (|xStar i|) q := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact hterm i
  have hsum_eq :
      ∑ i : Fin n, (x i * xStar i - (1 / p) * Real.rpow (|x i|) p) =
        (∑ i : Fin n, x i * xStar i) - (1 / p) * ∑ i : Fin n, Real.rpow (|x i|) p := by
    calc
      ∑ i : Fin n, (x i * xStar i - (1 / p) * Real.rpow (|x i|) p) =
          (∑ i : Fin n, x i * xStar i) - ∑ i : Fin n, (1 / p) * Real.rpow (|x i|) p := by
        simp [Finset.sum_sub_distrib]
      _ = (∑ i : Fin n, x i * xStar i) - (1 / p) * ∑ i : Fin n, Real.rpow (|x i|) p := by
        simp [Finset.mul_sum, mul_comm]
  calc
    (∑ i : Fin n, x i * xStar i) - (1 / p) * ∑ i : Fin n, Real.rpow (|x i|) p =
        ∑ i : Fin n, (x i * xStar i - (1 / p) * Real.rpow (|x i|) p) := by
      symm
      exact hsum_eq
    _ ≤ ∑ i : Fin n, (1 / q) * Real.rpow (|xStar i|) q := hsum
    _ = (1 / q) * ∑ i : Fin n, Real.rpow (|xStar i|) q := by
      simp [Finset.mul_sum, mul_comm]

/-- Multiplying by `|Real.sign r|` does not change `|r|^a` when `a > 0`. -/
private lemma abs_sign_mul_abs_rpow {r a : ℝ} (ha : 0 < a) :
    |Real.sign r| * Real.rpow (|r|) a = Real.rpow (|r|) a := by
  by_cases h : r = 0
  · subst h
    have ha' : a ≠ 0 := by linarith
    simp [Real.sign_zero, Real.zero_rpow, ha']
  ·
    have hr : r < 0 ∨ 0 < r := lt_or_gt_of_ne h
    have hsign : |Real.sign r| = 1 := by
      cases hr with
      | inl hneg => simp [Real.sign_of_neg hneg]
      | inr hpos => simp [Real.sign_of_pos hpos]
    simp [hsign]

/-- For Hölder-conjugate `p` and `q`, the coordinate Fenchel objective at
`x₀ i = Real.sign (xStar i) * |xStar i| ^ (q - 1)` equals the normalized sum
of the `q`-th powers of the absolute dual coordinates. -/
private lemma coordinatePower_objective_at_signedPower {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (xStar : Fin n → ℝ) :
    let x0 : Fin n → ℝ := fun i => Real.sign (xStar i) * Real.rpow (|xStar i|) (q - 1)
    ((x0 ⬝ᵥ xStar : ℝ) : EReal) -
        (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x0 i|) p) : EReal) =
      (((1 / q : ℝ) * ∑ i : Fin n, Real.rpow (|xStar i|) q) : EReal) := by
  classical
  dsimp
  set x0 : Fin n → ℝ := fun i => Real.sign (xStar i) * Real.rpow (|xStar i|) (q - 1) with hx0
  have hq1pos : 0 < q - 1 := by
    linarith [hpq.symm.lt]
  have hmul : (q - 1) * p = q := by
    have h := hpq.mul_eq_add
    linarith
  have hdot_term :
      ∀ i : Fin n, x0 i * xStar i = Real.rpow (|xStar i|) q := by
    intro i
    have hq1 : 0 ≤ q - 1 := le_of_lt hq1pos
    have hnonneg : 0 ≤ |xStar i| := abs_nonneg _
    calc
      x0 i * xStar i =
          Real.sign (xStar i) * xStar i * Real.rpow (|xStar i|) (q - 1) := by
        simp [hx0, mul_comm, mul_left_comm]
      _ = (Real.sign (xStar i) * xStar i) * Real.rpow (|xStar i|) (q - 1) := by
        simp [mul_assoc]
      _ = |xStar i| * Real.rpow (|xStar i|) (q - 1) := by
        simp [real_sign_mul_self_eq_abs]
      _ = Real.rpow (|xStar i|) q := by
        calc
          |xStar i| * Real.rpow (|xStar i|) (q - 1) =
              Real.rpow (|xStar i|) 1 * Real.rpow (|xStar i|) (q - 1) := by simp
          _ = Real.rpow (|xStar i|) (1 + (q - 1)) := by
            symm
            have h1 : 0 ≤ (1 : ℝ) := by norm_num
            simpa using (Real.rpow_add_of_nonneg hnonneg h1 hq1)
          _ = Real.rpow (|xStar i|) q := by
            have hq : 1 + (q - 1) = q := by ring
            simp [hq]
  have hdot : x0 ⬝ᵥ xStar = ∑ i : Fin n, Real.rpow (|xStar i|) q := by
    simp [dotProduct, hdot_term]
  have hpow_term :
      ∀ i : Fin n, Real.rpow (|x0 i|) p = Real.rpow (|xStar i|) q := by
    intro i
    have hnonneg : 0 ≤ Real.rpow (|xStar i|) (q - 1) := Real.rpow_nonneg (abs_nonneg _) _
    have habs :
        |Real.sign (xStar i)| * Real.rpow (|xStar i|) (q - 1) =
          Real.rpow (|xStar i|) (q - 1) :=
      abs_sign_mul_abs_rpow (r := xStar i) (a := q - 1) hq1pos
    have hx0abs :
        |x0 i| = |Real.sign (xStar i)| * Real.rpow (|xStar i|) (q - 1) := by
      calc
        |x0 i| = |Real.sign (xStar i) * Real.rpow (|xStar i|) (q - 1)| := by
          simp [hx0]
        _ = |Real.sign (xStar i)| * |Real.rpow (|xStar i|) (q - 1)| := by
          simp [abs_mul]
        _ = |Real.sign (xStar i)| * Real.rpow (|xStar i|) (q - 1) := by
          rw [abs_of_nonneg hnonneg]
    calc
      Real.rpow (|x0 i|) p = Real.rpow (Real.rpow (|xStar i|) (q - 1)) p := by
        rw [hx0abs, habs]
      _ = Real.rpow (|xStar i|) ((q - 1) * p) := by
        symm
        simpa using (Real.rpow_mul (abs_nonneg (xStar i)) (q - 1) p)
      _ = Real.rpow (|xStar i|) q := by
        simp [hmul]
  have hsum : ∑ i : Fin n, Real.rpow (|x0 i|) p = ∑ i : Fin n, Real.rpow (|xStar i|) q := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact hpow_term i
  have hreal :
      (x0 ⬝ᵥ xStar) - (1 / p) * ∑ i : Fin n, Real.rpow (|x0 i|) p =
        (1 / q) * ∑ i : Fin n, Real.rpow (|xStar i|) q := by
    set s : ℝ := ∑ i : Fin n, Real.rpow (|xStar i|) q
    calc
      (x0 ⬝ᵥ xStar) - (1 / p) * ∑ i : Fin n, Real.rpow (|x0 i|) p =
          s - (1 / p) * s := by
        rw [hdot, hsum]
      _ = (1 / q) * s := by
        have hqeq : (1 - 1 / p : ℝ) = 1 / q := by
          have h' : (1 / p : ℝ) + (1 / q : ℝ) = 1 := by
            simpa [one_div] using hpq.inv_add_inv_eq_one
          linarith
        calc
          s - (1 / p) * s = (1 - 1 / p) * s := by ring
          _ = (1 / q) * s := by rw [hqeq]
  exact_mod_cast hreal

/-- For `p > 1` and `1/p + 1/q = 1`, the coordinate Fenchel conjugate of
`(1/p) * ∑ i, |x i| ^ p` is `(1/q) * ∑ i, |xStar i| ^ q`, with both functions
coerced to `EReal`. -/
theorem fenchelConjugate_coordinatePower {n : ℕ} {p q : ℝ} (hp : 1 < p)
    (hpq : (1 / p) + (1 / q) = 1) :
    let f : (Fin n → ℝ) → EReal :=
      fun x => (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal)
    ERealConvex.fenchelConjugate f =
      fun xStar => (((1 / q : ℝ) * ∑ i : Fin n, Real.rpow (|xStar i|) q) : EReal) := by
  classical
  dsimp
  set f : (Fin n → ℝ) → EReal :=
    fun x => (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal) with hf
  have hpq' : p.HolderConjugate q := holderConjugate_of_one_div_add_one_div_eq_one (p := p) (q := q) hp hpq
  funext xStar
  apply le_antisymm
  ·
    unfold ERealConvex.fenchelConjugate
    refine sSup_le ?_
    rintro y ⟨x, rfl⟩
    have hreal :
        (x ⬝ᵥ xStar) - (1 / p) * ∑ i : Fin n, Real.rpow (|x i|) p ≤
          (1 / q) * ∑ i : Fin n, Real.rpow (|xStar i|) q := by
      simpa [dotProduct] using
        (coordinatePower_objective_le (p := p) (q := q) hpq' (xStar := xStar) (x := x))
    have hE :
        ((x ⬝ᵥ xStar : ℝ) : EReal) -
            (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal) ≤
          (((1 / q : ℝ) * ∑ i : Fin n, Real.rpow (|xStar i|) q) : EReal) := by
      exact_mod_cast hreal
    simpa [hf] using hE
  ·
    set x0 : Fin n → ℝ := fun i => Real.sign (xStar i) * Real.rpow (|xStar i|) (q - 1) with hx0
    have hval :
        ((x0 ⬝ᵥ xStar : ℝ) : EReal) -
            (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x0 i|) p) : EReal) =
          (((1 / q : ℝ) * ∑ i : Fin n, Real.rpow (|xStar i|) q) : EReal) := by
      simpa [hx0] using (coordinatePower_objective_at_signedPower (p := p) (q := q) hpq' xStar)
    have hsup :
        ((x0 ⬝ᵥ xStar : ℝ) : EReal) - f x0 ≤
          sSup (Set.range (fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - f x)) := by
      exact le_sSup ⟨x0, rfl⟩
    calc
      (((1 / q : ℝ) * ∑ i : Fin n, Real.rpow (|xStar i|) q) : EReal) =
          ((x0 ⬝ᵥ xStar : ℝ) : EReal) -
            (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x0 i|) p) : EReal) := by
        symm
        exact hval
      _ = ((x0 ⬝ᵥ xStar : ℝ) : EReal) - f x0 := by
        simp [hf, hx0]
      _ ≤ sSup (Set.range (fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - f x)) := hsup

end ERealConvex
