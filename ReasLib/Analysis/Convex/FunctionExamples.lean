/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Mul
public import ReasLib.Analysis.Convex.Sublinear.EReal
import Mathlib.Tactic.Linarith

/-!
# Examples of real and extended-real convex functions

The one-variable examples include exponentials, powers on the positive or
nonnegative half-line, the negative logarithm, and the reciprocal square
root of a positive constant minus the square of the variable. The restricted
functions are extended by positive infinity outside their domains.

A separate example gives an improper convex function taking both infinite
values and also a finite value. The absolute value gives a convex, positively
homogeneous function that fails to be linear.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 4.
-/

@[expose] public section

open scoped Matrix Topology

/-- `x ↦ x^p` is convex on `(0, ∞)` for `p ≤ 0`. -/
lemma convexOn_rpow_Ioi_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ p) := by
  by_cases hp0 : p = 0
  · subst hp0
    simpa [Real.rpow_zero] using!
      (convexOn_const (c := (1 : ℝ)) (hs := convex_Ioi (0 : ℝ)))
  have hconc_log : ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ => Real.log x) :=
    strictConcaveOn_log_Ioi.concaveOn
  have hconv_neglog : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => -Real.log x) := by
    exact (neg_convexOn_iff (f := fun x : ℝ => Real.log x) (s := Set.Ioi 0)).2 hconc_log
  have hconv_plog : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => p * Real.log x) := by
    have h := (ConvexOn.smul (c := -p) (hc := by linarith) hconv_neglog)
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using! h
  have himage : (fun x : ℝ => p * Real.log x) '' (Set.Ioi 0) = Set.univ := by
    ext y; constructor
    · intro hy; exact Set.mem_univ y
    · intro hy
      refine ⟨Real.exp (y / p), Real.exp_pos (y / p), ?_⟩
      have : p * (y / p) = y := by field_simp [hp0]
      simp [Real.log_exp, this]
  have hconv_exp :
      ConvexOn ℝ ((fun x : ℝ => p * Real.log x) '' Set.Ioi 0) Real.exp := by
    simpa [himage] using! (convexOn_exp : ConvexOn ℝ Set.univ Real.exp)
  have hmono_exp :
      MonotoneOn Real.exp ((fun x : ℝ => p * Real.log x) '' Set.Ioi 0) := by
    intro x hx y hy hxy
    exact Real.exp_monotone hxy
  have hconv_comp :
      ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => Real.exp (p * Real.log x)) :=
    ConvexOn.comp (g := Real.exp) (f := fun x : ℝ => p * Real.log x) (s := Set.Ioi 0)
      hconv_exp hconv_plog hmono_exp
  refine hconv_comp.congr ?_
  intro x hx
  have hx' : 0 < x := hx
  simp [Real.rpow_def_of_pos, hx', mul_comm]

/-- `x ↦ a^2 - x^2` is concave on `(-a, a)`. -/
private lemma concaveOn_sub_sq_Ioo (a : ℝ) :
    ConcaveOn ℝ (Set.Ioo (-a) a) (fun x : ℝ => a ^ 2 - x ^ 2) := by
  have hconv_sq : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x ^ (2 : ℕ)) := by
    simpa using!
      (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (hn := by decide))
  have hconv_sq' :
      ConvexOn ℝ (Set.Ioo (-a) a) (fun x : ℝ => x ^ (2 : ℕ)) :=
    hconv_sq.subset (by intro x hx; trivial) (convex_Ioo (-a) a)
  have hconc_neg_sq : ConcaveOn ℝ (Set.Ioo (-a) a) (fun x : ℝ => -(x ^ (2 : ℕ))) := by
    exact
      (neg_concaveOn_iff (f := fun x : ℝ => x ^ (2 : ℕ)) (s := Set.Ioo (-a) a)).2 hconv_sq'
  have hconc := hconc_neg_sq.add_const (a ^ 2)
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using! hconc

/-- Image of `x ↦ a^2 - x^2` on `(-a, a)` is `(0, a^2]`. -/
private lemma image_sub_sq_Ioo {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => a ^ 2 - x ^ 2) '' Set.Ioo (-a) a = Set.Ioc 0 (a ^ 2) := by
  ext y; constructor
  · intro hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx2 : x ^ 2 < a ^ 2 := by
      exact sq_lt_sq' hx.1 hx.2
    have hpos : 0 < a ^ 2 - x ^ 2 := by linarith
    have hle : a ^ 2 - x ^ 2 ≤ a ^ 2 := by linarith [sq_nonneg x]
    exact ⟨hpos, hle⟩
  · intro hy
    rcases hy with ⟨hypos, hyle⟩
    let x : ℝ := Real.sqrt (a ^ 2 - y)
    have hxnonneg : 0 ≤ x := by
      dsimp [x]; exact Real.sqrt_nonneg _
    have hx2 : x ^ 2 = a ^ 2 - y := by
      have hnonneg : 0 ≤ a ^ 2 - y := by linarith
      simpa [x] using! (Real.sq_sqrt hnonneg)
    have hx2lt : x ^ 2 < a ^ 2 := by
      have : a ^ 2 - y < a ^ 2 := by linarith [hypos]
      simpa [hx2] using! this
    have hxlt : x < a := by
      have ha_nonneg : 0 ≤ a := le_of_lt ha
      exact (sq_lt_sq₀ hxnonneg ha_nonneg).1 (by simpa using! hx2lt)
    have hxmem : x ∈ Set.Ioo (-a) a := by
      refine ⟨?_, hxlt⟩
      have hneg : -a < 0 := by linarith [ha]
      exact lt_of_lt_of_le hneg hxnonneg
    have hxeq : a ^ 2 - x ^ 2 = y := by linarith [hx2]
    exact ⟨x, hxmem, hxeq⟩

/-- The real exponential with any linear coefficient is convex on the whole coordinate line. -/
theorem convexFunctionOn_exp_mul :
    (∀ a : Real,
      ConvexFunctionOn (Set.univ) (fun x : Fin 1 → Real =>
        (Real.exp (a * x 0) : EReal))) := by
  classical
  intro a
  have hconv_exp : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (a * x)) := by
    simpa [Function.comp, mul_comm, mul_left_comm, mul_assoc] using!
      (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ a))
  have hconv_fin : ConvexOn ℝ Set.univ (fun x : Fin 1 → ℝ => Real.exp (a * x 0)) := by
    simpa using!
      (hconv_exp.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
  simpa using! (convexFunctionOn_of_convexOn_real (S := Set.univ) hconv_fin)

/-- A real power with exponent at least one, extended by top off the nonnegative ray, is convex. -/
theorem convexFunctionOn_rpow_nonneg :
    (∀ p : Real, 1 ≤ p →
      ConvexFunctionOn (Set.univ) (fun x : Fin 1 → Real =>
        if 0 ≤ x 0 then ((Real.rpow (x 0) p : Real) : EReal) else (⊤ : EReal))) := by
  classical
  intro p hp
  let C : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}
  have hconv_rpow : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ p) :=
    convexOn_rpow hp
  have hconv_fin' :
      ConvexOn ℝ ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ici 0)
        (fun x : Fin 1 → ℝ => (x 0) ^ p) := by
    simpa using!
      (hconv_rpow.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
  have hC :
      C = ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ici 0) := by
    ext x; simp [C, Set.mem_Ici]
  have hconv_fin : ConvexOn ℝ C (fun x : Fin 1 → ℝ => (x 0) ^ p) := by
    simpa [hC] using! hconv_fin'
  have hconvE :
      ConvexFunctionOn Set.univ (fun x : Fin 1 → ℝ =>
        if x ∈ C then ((x 0) ^ p : ℝ) else (⊤ : EReal)) :=
    convexFunctionOn_univ_if_top (C := C) (g := fun x : Fin 1 → ℝ => (x 0) ^ p) hconv_fin
  simpa [C] using! hconvE

/-- The negative real power with exponent between zero and one, extended by top off the nonnegative ray, is convex. -/
theorem convexFunctionOn_neg_rpow_nonneg :
    (∀ p : Real, 0 ≤ p → p ≤ 1 →
      ConvexFunctionOn (Set.univ) (fun x : Fin 1 → Real =>
        if 0 ≤ x 0 then ((- Real.rpow (x 0) p : Real) : EReal) else (⊤ : EReal))) := by
  classical
  intro p hp0 hp1
  let C : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ p) :=
    Real.concaveOn_rpow hp0 hp1
  have hconv_neg : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => -(x ^ p)) := by
    exact (neg_convexOn_iff (f := fun x : ℝ => x ^ p) (s := Set.Ici 0)).2 hconc
  have hconv_fin' :
      ConvexOn ℝ ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ici 0)
        (fun x : Fin 1 → ℝ => -(x 0) ^ p) := by
    simpa using!
      (hconv_neg.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
  have hC :
      C = ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ici 0) := by
    ext x; simp [C, Set.mem_Ici]
  have hconv_fin : ConvexOn ℝ C (fun x : Fin 1 → ℝ => -(x 0) ^ p) := by
    simpa [hC] using! hconv_fin'
  have hconvE :
      ConvexFunctionOn Set.univ (fun x : Fin 1 → ℝ =>
        if x ∈ C then ((-(x 0) ^ p : ℝ) : EReal) else (⊤ : EReal)) :=
    convexFunctionOn_univ_if_top (C := C) (g := fun x : Fin 1 → ℝ => -(x 0) ^ p) hconv_fin
  simpa [C] using! hconvE

/-- A nonpositive real power, extended by top off the positive ray, is convex. -/
theorem convexFunctionOn_rpow_pos :
    (∀ p : Real, p ≤ 0 →
      ConvexFunctionOn (Set.univ) (fun x : Fin 1 → Real =>
        if 0 < x 0 then ((Real.rpow (x 0) p : Real) : EReal) else (⊤ : EReal))) := by
  classical
  intro p hp
  let C : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  have hconv_rpow : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ p) :=
    convexOn_rpow_Ioi_of_nonpos hp
  have hconv_fin' :
      ConvexOn ℝ ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ioi 0)
        (fun x : Fin 1 → ℝ => (x 0) ^ p) := by
    simpa using!
      (hconv_rpow.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
  have hC :
      C = ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ioi 0) := by
    ext x; simp [C, Set.mem_Ioi]
  have hconv_fin : ConvexOn ℝ C (fun x : Fin 1 → ℝ => (x 0) ^ p) := by
    simpa [hC] using! hconv_fin'
  have hconvE :
      ConvexFunctionOn Set.univ (fun x : Fin 1 → ℝ =>
        if x ∈ C then ((x 0) ^ p : ℝ) else (⊤ : EReal)) :=
    convexFunctionOn_univ_if_top (C := C) (g := fun x : Fin 1 → ℝ => (x 0) ^ p) hconv_fin
  simpa [C] using! hconvE

/-- For a positive radius, the inverse square root of the radius squared minus the coordinate squared, extended by top outside the open interval, is convex. -/
theorem convexFunctionOn_inv_sqrt_sub_sq :
    (∀ a : Real, 0 < a →
      ConvexFunctionOn (Set.univ) (fun x : Fin 1 → Real =>
        if |x 0| < a then
          ((Real.rpow (a ^ 2 - (x 0) ^ 2) (-((1 : Real) / 2)) : Real) : EReal)
        else (⊤ : EReal))) := by
  classical
  intro a ha
  let C : Set (Fin 1 → ℝ) := {x | |x 0| < a}
  have hconc_sub : ConcaveOn ℝ (Set.Ioo (-a) a) (fun x : ℝ => a ^ 2 - x ^ 2) :=
    concaveOn_sub_sq_Ioo a
  have hconv_rpow :
      ConvexOn ℝ (Set.Ioi 0) (fun y : ℝ => y ^ (-((1 : ℝ) / 2))) :=
    convexOn_rpow_Ioi_of_nonpos (by linarith)
  have hanti_rpow :
      AntitoneOn (fun y : ℝ => y ^ (-((1 : ℝ) / 2))) (Set.Ioi 0) :=
    Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)
  have himage :
      (fun x : ℝ => a ^ 2 - x ^ 2) '' Set.Ioo (-a) a = Set.Ioc 0 (a ^ 2) :=
    image_sub_sq_Ioo (a := a) ha
  have hconv_image :
      Convex ℝ ((fun x : ℝ => a ^ 2 - x ^ 2) '' Set.Ioo (-a) a) := by
    simpa [himage] using! (convex_Ioc (0 : ℝ) (a ^ 2))
  have hsubset :
      (fun x : ℝ => a ^ 2 - x ^ 2) '' Set.Ioo (-a) a ⊆ Set.Ioi 0 := by
    intro y hy
    have : y ∈ Set.Ioc 0 (a ^ 2) := by simpa [himage] using! hy
    exact this.1
  have hconv_rpow' :
      ConvexOn ℝ ((fun x : ℝ => a ^ 2 - x ^ 2) '' Set.Ioo (-a) a)
        (fun y : ℝ => y ^ (-((1 : ℝ) / 2))) :=
    hconv_rpow.subset hsubset hconv_image
  have hanti_rpow' :
      AntitoneOn (fun y : ℝ => y ^ (-((1 : ℝ) / 2)))
        ((fun x : ℝ => a ^ 2 - x ^ 2) '' Set.Ioo (-a) a) := by
    intro x hx y hy hxy
    exact hanti_rpow (hsubset hx) (hsubset hy) hxy
  have hconv_comp :
      ConvexOn ℝ (Set.Ioo (-a) a)
        (fun x : ℝ => (a ^ 2 - x ^ 2) ^ (-((1 : ℝ) / 2))) :=
    ConvexOn.comp_concaveOn
      (g := fun y : ℝ => y ^ (-((1 : ℝ) / 2)))
      (f := fun x : ℝ => a ^ 2 - x ^ 2) (s := Set.Ioo (-a) a)
      hconv_rpow' hconc_sub hanti_rpow'
  have hconv_fin' :
      ConvexOn ℝ
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ioo (-a) a)
        (fun x : Fin 1 → ℝ => (a ^ 2 - (x 0) ^ 2) ^ (-((1 : ℝ) / 2))) := by
    simpa using!
      (hconv_comp.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
  have hC :
      C = ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ioo (-a) a) := by
    ext x; simp [C, abs_lt, Set.mem_Ioo]
  have hconv_fin :
      ConvexOn ℝ C (fun x : Fin 1 → ℝ => (a ^ 2 - (x 0) ^ 2) ^ (-((1 : ℝ) / 2))) := by
    simpa [hC] using! hconv_fin'
  have hconvE :
      ConvexFunctionOn Set.univ (fun x : Fin 1 → ℝ =>
        if x ∈ C then
          ((a ^ 2 - (x 0) ^ 2) ^ (-((1 : ℝ) / 2)) : ℝ)
        else (⊤ : EReal)) :=
    convexFunctionOn_univ_if_top
      (C := C) (g := fun x : Fin 1 → ℝ => (a ^ 2 - (x 0) ^ 2) ^ (-((1 : ℝ) / 2)))
      hconv_fin
  simpa [C] using! hconvE

/-- The negative logarithm, extended by top off the positive ray, is convex. -/
theorem convexFunctionOn_neg_log :
    ConvexFunctionOn (Set.univ) (fun x : Fin 1 → Real =>
      if 0 < x 0 then ((- Real.log (x 0) : Real) : EReal) else (⊤ : EReal)) := by
  classical
  let C : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  have hconc_log : ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ => Real.log x) :=
    strictConcaveOn_log_Ioi.concaveOn
  have hconv_neglog :
      ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => -Real.log x) := by
    exact (neg_convexOn_iff (f := fun x : ℝ => Real.log x) (s := Set.Ioi 0)).2 hconc_log
  have hconv_fin' :
      ConvexOn ℝ ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ioi 0)
        (fun x : Fin 1 → ℝ => -Real.log (x 0)) := by
    simpa using!
      (hconv_neglog.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
  have hC :
      C = ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ⁻¹' Set.Ioi 0) := by
    ext x; simp [C, Set.mem_Ioi]
  have hconv_fin :
      ConvexOn ℝ C (fun x : Fin 1 → ℝ => -Real.log (x 0)) := by
    simpa [hC] using! hconv_fin'
  have hconvE :
      ConvexFunctionOn Set.univ (fun x : Fin 1 → ℝ =>
        if x ∈ C then ((-Real.log (x 0) : ℝ) : EReal) else (⊤ : EReal)) :=
    convexFunctionOn_univ_if_top (C := C) (g := fun x : Fin 1 → ℝ => -Real.log (x 0))
      hconv_fin
  simpa [C] using! hconvE

/-- An improper convex function on `ℝ` that is not identically
`+∞` or `-∞` is given by `f x = -∞` if `|x| < 1`, `f x = 0` if `|x| = 1`,
and `f x = +∞` if `|x| > 1`. -/
lemma improperConvexExample :
    (let f : (Fin 1 → Real) → EReal :=
      fun x =>
        if |x 0| < 1 then (⊥ : EReal)
        else if |x 0| = 1 then ((0 : Real) : EReal)
        else (⊤ : EReal);
    ImproperConvexFunctionOn (Set.univ) f ∧
      ¬ (∀ x, f x = (⊤ : EReal)) ∧
      ¬ (∀ x, f x = (⊥ : EReal))) := by
  classical
  let f : (Fin 1 → Real) → EReal :=
    fun x =>
      if |x 0| < 1 then (⊥ : EReal)
      else if |x 0| = 1 then ((0 : Real) : EReal)
      else (⊤ : EReal)
  have hconv : ConvexFunctionOn (Set.univ) f := by
    unfold ConvexFunctionOn
    intro p hp q hq a b ha hb hab
    set x : Real := p.1 0
    set y : Real := q.1 0
    have hp' : f p.1 ≤ (p.2 : EReal) := mem_epigraph_univ_iff.mp hp
    have hq' : f q.1 ≤ (q.2 : EReal) := mem_epigraph_univ_iff.mp hq
    have hx_le : |x| ≤ 1 := by
      by_contra hx_gt
      have hx_gt' : 1 < |x| := lt_of_not_ge hx_gt
      have hlt : ¬ |x| < 1 := not_lt_of_ge (le_of_lt hx_gt')
      have hEq : |x| ≠ 1 := ne_of_gt hx_gt'
      have hf_top : f p.1 = (⊤ : EReal) := by
        simp [f, x, hlt, hEq]
      have hle := hp'
      rw [hf_top] at hle
      exact (not_top_le_coe p.2) hle
    have hy_le : |y| ≤ 1 := by
      by_contra hy_gt
      have hy_gt' : 1 < |y| := lt_of_not_ge hy_gt
      have hlt : ¬ |y| < 1 := not_lt_of_ge (le_of_lt hy_gt')
      have hEq : |y| ≠ 1 := ne_of_gt hy_gt'
      have hf_top : f q.1 = (⊤ : EReal) := by
        simp [f, y, hlt, hEq]
      have hle := hq'
      rw [hf_top] at hle
      exact (not_top_le_coe q.2) hle
    have hp2_nonneg : |x| = 1 → 0 ≤ p.2 := by
      intro hx_eq
      have hf0 : f p.1 = (0 : EReal) := by
        simp [f, x, hx_eq]
      have hle : (0 : EReal) ≤ (p.2 : EReal) := by
        simpa [hf0] using hp'
      have hle' : ((0 : Real) : EReal) ≤ (p.2 : EReal) := by
        simpa using hle
      exact (EReal.coe_le_coe_iff).1 hle'
    have hq2_nonneg : |y| = 1 → 0 ≤ q.2 := by
      intro hy_eq
      have hf0 : f q.1 = (0 : EReal) := by
        simp [f, y, hy_eq]
      have hle : (0 : EReal) ≤ (q.2 : EReal) := by
        simpa [hf0] using hq'
      have hle' : ((0 : Real) : EReal) ≤ (q.2 : EReal) := by
        simpa using hle
      exact (EReal.coe_le_coe_iff).1 hle'
    have hcomb : (a • p.1 + b • q.1) 0 = a * x + b * y := by
      simp [x, y, smul_eq_mul]
    have hcomb2 : (a • p + b • q).2 = a * p.2 + b * q.2 := by
      simp [smul_eq_mul]
    have habs_le : |a * x + b * y| ≤ 1 := by
      have htri : |a * x + b * y| ≤ |a * x| + |b * y| := by
        simpa using abs_add_le (a * x) (b * y)
      have hax : |a * x| ≤ a * 1 := by
        have hax' : a * |x| ≤ a * 1 := mul_le_mul_of_nonneg_left hx_le ha
        simpa [abs_mul, abs_of_nonneg ha] using hax'
      have hby : |b * y| ≤ b * 1 := by
        have hby' : b * |y| ≤ b * 1 := mul_le_mul_of_nonneg_left hy_le hb
        simpa [abs_mul, abs_of_nonneg hb] using hby'
      have hsum : |a * x| + |b * y| ≤ a * 1 + b * 1 := add_le_add hax hby
      have hsum' : |a * x| + |b * y| ≤ 1 := by
        simpa [hab, mul_one] using hsum
      exact le_trans htri hsum'
    have hle :
        f (a • p.1 + b • q.1) ≤ ((a • p + b • q).2 : EReal) := by
      by_cases hlt : |a * x + b * y| < 1
      · have hlt' : |a * p.1 0 + b * q.1 0| < 1 := by
          simpa [x, y] using hlt
        have hf : f (a • p.1 + b • q.1) = (⊥ : EReal) := by
          simp [f, hlt']
        simp [hf]
      · have hEq : |a * x + b * y| = 1 := by
          have hge : 1 ≤ |a * x + b * y| := le_of_not_gt hlt
          exact le_antisymm habs_le hge
        have hlt' : ¬ |a * p.1 0 + b * q.1 0| < 1 := by
          simpa [x, y] using hlt
        have hEq' : |a * p.1 0 + b * q.1 0| = 1 := by
          simpa [x, y] using hEq
        have hnonneg : 0 ≤ a * p.2 + b * q.2 := by
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith [hab, ha0]
            have hy_eq : |y| = 1 := by
              simpa [ha0, hb1] using hEq
            have hq_nonneg : 0 ≤ q.2 := hq2_nonneg hy_eq
            simpa [ha0, hb1] using hq_nonneg
          · by_cases hb0 : b = 0
            · have ha1 : a = 1 := by linarith [hab, hb0]
              have hx_eq : |x| = 1 := by
                simpa [ha1, hb0] using hEq
              have hp_nonneg : 0 ≤ p.2 := hp2_nonneg hx_eq
              simpa [ha1, hb0] using hp_nonneg
            · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
              have htri' : 1 ≤ a * |x| + b * |y| := by
                have htri'' : |a * x + b * y| ≤ a * |x| + b * |y| := by
                  simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
                    (abs_add_le (a * x) (b * y))
                simpa [hEq] using htri''
              have hx_ge : ¬ |x| < 1 := by
                intro hx_lt
                have hax_lt : a * |x| < a * 1 := mul_lt_mul_of_pos_left hx_lt ha_pos
                have hby_le : b * |y| ≤ b * 1 := mul_le_mul_of_nonneg_left hy_le hb
                have hsum_lt : a * |x| + b * |y| < a * 1 + b * 1 :=
                  add_lt_add_of_lt_of_le hax_lt hby_le
                have hsum_lt' : a * |x| + b * |y| < 1 := by
                  simpa [hab, mul_one] using hsum_lt
                exact (not_lt_of_ge htri') hsum_lt'
              have hy_ge : ¬ |y| < 1 := by
                intro hy_lt
                have hby_lt : b * |y| < b * 1 := mul_lt_mul_of_pos_left hy_lt hb_pos
                have hax_le : a * |x| ≤ a * 1 := mul_le_mul_of_nonneg_left hx_le ha
                have hsum_lt : a * |x| + b * |y| < a * 1 + b * 1 :=
                  add_lt_add_of_le_of_lt hax_le hby_lt
                have hsum_lt' : a * |x| + b * |y| < 1 := by
                  simpa [hab, mul_one] using hsum_lt
                exact (not_lt_of_ge htri') hsum_lt'
              have hx_eq : |x| = 1 := le_antisymm hx_le (le_of_not_gt hx_ge)
              have hy_eq : |y| = 1 := le_antisymm hy_le (le_of_not_gt hy_ge)
              have hp_nonneg : 0 ≤ p.2 := hp2_nonneg hx_eq
              have hq_nonneg : 0 ≤ q.2 := hq2_nonneg hy_eq
              exact add_nonneg (mul_nonneg ha hp_nonneg) (mul_nonneg hb hq_nonneg)
        have hf : f (a • p.1 + b • q.1) = (0 : EReal) := by
          simp [f, hEq']
        have hle0 : (0 : EReal) ≤ ((a • p + b • q).2 : EReal) := by
          have hle' :
              ((0 : Real) : EReal) ≤ ((a * p.2 + b * q.2 : Real) : EReal) :=
            (EReal.coe_le_coe_iff).2 hnonneg
          simpa [hcomb2] using hle'
        simpa [hf] using hle0
    exact mem_epigraph_univ_iff.mpr hle
  have hnotproper : ¬ ProperConvexFunctionOn (Set.univ) f := by
    intro hproper
    have hbot : f (fun _ => (0 : Real)) = (⊥ : EReal) := by
      simp [f]
    exact (hproper.2.2 (fun _ => (0 : Real)) (by simp)) hbot
  have hnot_top : ¬ ∀ x, f x = (⊤ : EReal) := by
    intro h
    have h0 := h (fun _ => (0 : Real))
    simp [f] at h0
  have hnot_bot : ¬ ∀ x, f x = (⊥ : EReal) := by
    intro h
    have h2 := h (fun _ => (2 : Real))
    simp [f] at h2
  refine ⟨⟨hconv, hnotproper⟩, hnot_top, hnot_bot⟩

/-- The absolute value is positively homogeneous as an `EReal`-valued function. -/
lemma posHom_abs_ereal :
    PositivelyHomogeneous (fun x : Fin 1 → Real => ((|x 0| : Real) : EReal)) := by
  intro x t ht
  rw [EReal.real_smul_def]
  have ht0 : 0 ≤ t := le_of_lt ht
  calc
    ((|((t • x) 0)| : Real) : EReal) = ((|t * x 0| : Real) : EReal) := by
      simp [Pi.smul_apply, smul_eq_mul]
    _ = ((|t| * |x 0| : Real) : EReal) := by
      simp [abs_mul]
    _ = ((t * |x 0| : Real) : EReal) := by
      simp [abs_of_nonneg ht0]
    _ = (t : EReal) * ((|x 0| : Real) : EReal) := by
      simp [EReal.coe_mul]

/-- The absolute value is subadditive when coerced to `EReal`. -/
lemma subadditive_abs_ereal :
    ∀ x y : Fin 1 → Real,
      ((|x 0 + y 0| : Real) : EReal) ≤
        ((|x 0| : Real) : EReal) + ((|y 0| : Real) : EReal) := by
  intro x y
  have hreal : |x 0 + y 0| ≤ |x 0| + |y 0| := by
    simpa using abs_add_le (x 0) (y 0)
  have hcoe :
      ((|x 0 + y 0| : Real) : EReal) ≤ ((|x 0| + |y 0| : Real) : EReal) :=
    (EReal.coe_le_coe_iff).2 hreal
  simpa [EReal.coe_add] using hcoe

/-- The absolute value is not linear as an `EReal`-valued function. -/
lemma abs_not_linear_ereal :
    ¬ ∃ a : Real, ∀ x : Fin 1 → Real,
      ((|x 0| : Real) : EReal) = ((a * x 0 : Real) : EReal) := by
  rintro ⟨a, ha⟩
  have h1E : ((|1| : Real) : EReal) = ((a * 1 : Real) : EReal) := by
    simpa using ha (fun _ => (1 : Real))
  have h1' : (|1| : Real) = a * 1 := (EReal.coe_eq_coe_iff).1 h1E
  have h1 : (1 : Real) = a := by
    simpa using h1'
  have hnegE : ((|(-1 : Real)| : Real) : EReal) = ((a * (-1) : Real) : EReal) := by
    simpa using ha (fun _ => (-1 : Real))
  have hneg' : (|(-1 : Real)| : Real) = a * (-1) := (EReal.coe_eq_coe_iff).1 hnegE
  have hneg : (1 : Real) = -a := by
    simpa using hneg'
  have hcontra : (1 : Real) = -1 := by
    simpa [h1] using hneg
  linarith

/-- An example of a positively homogeneous convex function which is not
simply a linear function is `f(x) = |x|`. -/
lemma positivelyHomogeneous_convex_abs_not_linear :
    (let f : (Fin 1 → Real) → EReal := fun x => ((|x 0| : Real) : EReal);
    PositivelyHomogeneous f ∧ ConvexFunction f ∧
      ¬ (∃ a : Real, ∀ x : Fin 1 → Real, f x = ((a * x 0 : Real) : EReal))) := by
  have hpos :
      PositivelyHomogeneous (fun x : Fin 1 → Real => ((|x 0| : Real) : EReal)) :=
    posHom_abs_ereal
  have hconv :
      ConvexFunction (fun x : Fin 1 → Real => ((|x 0| : Real) : EReal)) := by
    refine (convexFunction_iff_subadditive_of_posHom
      (f := fun x : Fin 1 → Real => ((|x 0| : Real) : EReal)) hpos
      (by
        intro x
        simp)).2 ?_
    intro x y
    simpa using subadditive_abs_ereal x y
  have hnot :
      ¬ ∃ a : Real, ∀ x : Fin 1 → Real,
        ((|x 0| : Real) : EReal) = ((a * x 0 : Real) : EReal) :=
    abs_not_linear_ereal
  dsimp
  exact ⟨hpos, hconv, hnot⟩
