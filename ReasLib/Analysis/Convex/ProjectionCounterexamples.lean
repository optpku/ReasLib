/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.FiberInfimum
public import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.GeometricMean.Convexity
import ReasLib.Analysis.Convex.HyperbolicRegion
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for projections of closed convex sets

The epigraph of the reciprocal on the positive ray is closed and convex, but its
first-coordinate projection is the open positive ray. A second example extends
`exp(-√(x₀ x₁))` from the nonnegative orthant by positive infinity. The extension
is closed, proper, and convex, and its height-preserving epigraph projection
fails to be closed. Its first-coordinate fiber infimum is zero on positive
inputs, one at zero, and positive infinity on negative inputs, so it fails to be
lower semicontinuous at zero.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 9.
-/

public section

open scoped BigOperators Topology

namespace ReasLib.Analysis.Convex

/-- The first-coordinate projection of the epigraph of the top-extended orthant function
`exp(-sqrt(x₀ * x₁))` is not closed, and its three-branch value function is not lower
semicontinuous at zero. -/
private lemma image_epigraph_not_closed_and_Ah_not_lsc :
    let h : (Fin 2 → Real) → EReal :=
      fun x =>
        if 0 ≤ x 0 ∧ 0 ≤ x 1 then
          (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
        else
          (⊤ : EReal)
    let A : (Fin 2 → Real) → Real := fun x => x 0
    let B : (Fin 2 → Real) × Real → Real × Real := fun p => (A p.1, p.2)
    let Ah : Real → EReal :=
      fun xi1 =>
        if 0 < xi1 then (0 : EReal) else if xi1 = 0 then (1 : EReal) else (⊤ : EReal)
    ¬ IsClosed (Set.image B (epigraph (Set.univ : Set (Fin 2 → Real)) h)) ∧
      ¬ LowerSemicontinuousAt Ah 0 := by
  classical
  simp
  set h : (Fin 2 → Real) → EReal :=
      fun x =>
        if 0 ≤ x 0 ∧ 0 ≤ x 1 then
          (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
        else
          (⊤ : EReal) with h_def
  set A : (Fin 2 → Real) → Real := fun x => x 0 with A_def
  set B : (Fin 2 → Real) × Real → Real × Real := fun p => (A p.1, p.2) with B_def
  set Ah : Real → EReal :=
      fun xi1 =>
        if 0 < xi1 then (0 : EReal) else if xi1 = 0 then (1 : EReal) else (⊤ : EReal) with Ah_def
  refine And.intro ?_ ?_
  · intro hclosed
    set S : Set (Real × Real) :=
        Set.image B (epigraph (Set.univ : Set (Fin 2 → Real)) h) with S_def
    have hmem_image :
        ∀ n : ℕ, (1, Real.exp (-(n : Real))) ∈ S := by
      intro n
      let x : Fin 2 → Real := fun i => if i = 0 then (1 : Real) else (n : Real) ^ 2
      have hx0 : x 0 = (1 : Real) := by simp [x]
      have hx1 : x 1 = (n : Real) ^ 2 := by simp [x]
      have hx_nonneg : 0 ≤ x 0 ∧ 0 ≤ x 1 := by
        exact ⟨by simp [hx0], by simp [hx1]⟩
      have hsqrt : Real.sqrt (x 0 * x 1) = (n : Real) := by
        have hn : (0 : Real) ≤ (n : Real) := by exact_mod_cast (Nat.cast_nonneg n)
        calc
          Real.sqrt (x 0 * x 1) = Real.sqrt ((n : Real) ^ 2) := by simp [hx0, hx1]
          _ = |(n : Real)| := Real.sqrt_sq_eq_abs _
          _ = (n : Real) := abs_of_nonneg hn
      have hval : h x = (Real.exp (-(n : Real)) : EReal) := by
        simp [h_def, hx_nonneg, hsqrt]
      have hmem_epi : (x, Real.exp (-(n : Real))) ∈
          epigraph (Set.univ : Set (Fin 2 → Real)) h := by
        refine And.intro ?_ ?_
        · trivial
        · simp [hval]
      refine ⟨(x, Real.exp (-(n : Real))), hmem_epi, ?_⟩
      simp [B_def, A_def, hx0]
    have hmem_closure : (1, (0 : Real)) ∈ closure S := by
      refine (mem_closure_iff_seq_limit).2 ?_
      refine ⟨fun n : ℕ => (1, Real.exp (-(n : Real))), ?_, ?_⟩
      · intro n
        simpa [S_def] using hmem_image n
      · have h1 :
            Filter.Tendsto (fun _ : ℕ => (1 : Real)) Filter.atTop (𝓝 (1 : Real)) :=
          tendsto_const_nhds
        have h2 :
            Filter.Tendsto (fun n : ℕ => Real.exp (-(n : Real))) Filter.atTop
              (𝓝 (0 : Real)) := by
          have h' :
              Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (𝓝 (0 : Real)) :=
            by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero :
              Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (𝓝 (0 : Real)))
          exact h'.comp tendsto_natCast_atTop_atTop
        exact Filter.Tendsto.prodMk_nhds h1 h2
    have hnotmem : (1, (0 : Real)) ∉ S := by
      intro hmem
      rcases hmem with ⟨p, hp, hpB⟩
      rcases p with ⟨x, μ⟩
      have hx0 : x 0 = (1 : Real) := by
        have := congrArg Prod.fst hpB
        simpa [B_def, A_def] using this
      have hμ : μ = (0 : Real) := by
        have := congrArg Prod.snd hpB
        simpa [B_def] using this
      have hx0_nonneg : 0 ≤ x 0 := by simp [hx0]
      have hle : h x ≤ (0 : EReal) := by
        rcases hp with ⟨-, hle'⟩
        simpa [hμ] using hle'
      by_cases hx1 : 0 ≤ x 1
      · have hle' := hle
        simp [h_def, hx0_nonneg, hx1] at hle'
        exact (not_le_of_gt (Real.exp_pos _)) hle'
      · have hle' := hle
        simp [h_def, hx0_nonneg, hx1] at hle'
    have hclosure_eq : closure S = S := IsClosed.closure_eq hclosed
    have hmem' : (1, (0 : Real)) ∈ S := by
      simpa [hclosure_eq] using hmem_closure
    exact hnotmem hmem'
  · intro hls
    have hAh0 : Ah 0 = (1 : EReal) := by simp [Ah_def]
    have hy_real : (1 / 2 : ℝ) < (1 : ℝ) := by norm_num
    have hy : ((1 / 2 : ℝ) : EReal) < Ah 0 := by
      have hy' : ((1 / 2 : ℝ) : EReal) < (1 : EReal) :=
        (EReal.coe_lt_coe_iff).2 hy_real
      simpa [hAh0] using hy'
    have hnhds :
        {x : Real | ((1 / 2 : ℝ) : EReal) < Ah x} ∈ 𝓝 (0 : Real) := hls _ hy
    rcases (Metric.mem_nhds_iff.mp hnhds) with ⟨ε, hε, hball⟩
    have hxball : (ε / 2 : Real) ∈ Metric.ball (0 : Real) ε := by
      have hhalf_nonneg : 0 ≤ (ε / 2 : Real) := by nlinarith [hε]
      have hhalf_lt : (ε / 2 : Real) < ε := by nlinarith [hε]
      have hx' : |(ε / 2 : Real)| < ε := by
        simpa [abs_of_nonneg hhalf_nonneg] using hhalf_lt
      simpa [Metric.ball, Real.dist_eq] using hx'
    have hxmem : ((1 / 2 : ℝ) : EReal) < Ah (ε / 2) := hball hxball
    have hpos : 0 < (ε / 2 : Real) := by nlinarith [hε]
    have hAhpos : Ah (ε / 2) = (0 : EReal) := by simp [Ah_def, hpos]
    have hxmem' : ((1 / 2 : ℝ) : EReal) < (0 : EReal) := by
      simpa [hAhpos] using hxmem
    have : (1 / 2 : ℝ) < (0 : ℝ) := by
      simpa [EReal.coe_lt_coe_iff] using hxmem'
    nlinarith

/-- Image of the nonnegative orthant under `x ↦ -sqrt(x0*x1)` is `(-∞, 0]`. -/
private lemma image_neg_sqrt_mul_nonneg :
    (fun x : Fin 2 → Real => -(Real.sqrt (x 0 * x 1))) '' {x | 0 ≤ x 0 ∧ 0 ≤ x 1} =
      Set.Iic (0 : Real) := by
  ext t; constructor
  · intro ht
    rcases ht with ⟨x, hx, rfl⟩
    have hsqrt_nonneg : 0 ≤ Real.sqrt (x 0 * x 1) := Real.sqrt_nonneg _
    exact neg_nonpos.mpr hsqrt_nonneg
  · intro ht
    have ht' : t ≤ (0 : Real) := by simpa using ht
    have hnonneg : 0 ≤ -t := by linarith
    let x : Fin 2 → Real := fun i => if i = 0 then (1 : Real) else (-t) ^ 2
    have hx0 : x 0 = (1 : Real) := by simp [x]
    have hx1 : x 1 = (-t) ^ 2 := by simp [x]
    have hx_nonneg : 0 ≤ x 0 ∧ 0 ≤ x 1 := by
      refine ⟨by simp [hx0], ?_⟩
      have hx1_nonneg : 0 ≤ (-t) ^ 2 := by nlinarith
      simpa [hx1] using hx1_nonneg
    refine ⟨x, hx_nonneg, ?_⟩
    have hsqrt : Real.sqrt (x 0 * x 1) = -t := by
      calc
        Real.sqrt (x 0 * x 1) = Real.sqrt ((-t) ^ 2) := by simp [hx0, hx1]
        _ = |(-t)| := Real.sqrt_sq_eq_abs _
        _ = -t := abs_of_nonneg hnonneg
    simp [hsqrt]

/-- Convexity of `x ↦ exp(-sqrt(x0*x1))` on the nonnegative orthant. -/
private lemma convexOn_exp_neg_sqrt_mul_nonneg :
    ConvexOn ℝ {x : Fin 2 → Real | 0 ≤ x 0 ∧ 0 ≤ x 1}
      (fun x => Real.exp (-(Real.sqrt (x 0 * x 1)))) := by
  classical
  let C : Set (Fin 2 → Real) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  have hconv_neg :
      ConvexOn ℝ C (fun x => -(Real.sqrt (x 0 * x 1))) := by
    have hconv_rpow :
        ConvexOn ℝ C (fun x => -(Real.rpow (x 0 * x 1) (1 / (2 : Real)))) := by
      simpa [C, Fin.forall_fin_two, Fin.prod_univ_two] using
        (convexOn_negGeomMean_nonneg (n := 2) (by decide))
    refine hconv_rpow.congr ?_
    intro x hx
    simp [Real.sqrt_eq_rpow]
  have hconv_exp_Iic : ConvexOn ℝ (Set.Iic (0 : Real)) Real.exp := by
    have hconv_univ : ConvexOn ℝ (Set.univ : Set Real) Real.exp := convexOn_exp
    refine (ConvexOn.subset (s := Set.Iic (0 : Real)) (t := Set.univ) hconv_univ ?_ ?_)
    · intro x hx; exact Set.mem_univ x
    · simpa using (convex_Iic (r := (0 : Real)))
  have hconv_exp :
      ConvexOn ℝ ((fun x : Fin 2 → Real => -(Real.sqrt (x 0 * x 1))) '' C) Real.exp := by
    simpa [C, image_neg_sqrt_mul_nonneg] using hconv_exp_Iic
  have hmono :
      MonotoneOn Real.exp ((fun x : Fin 2 → Real => -(Real.sqrt (x 0 * x 1))) '' C) := by
    intro x hx y hy hxy
    exact Real.exp_monotone hxy
  have hcomp :=
    (ConvexOn.comp (g := Real.exp)
      (f := fun x : Fin 2 → Real => -(Real.sqrt (x 0 * x 1))) (s := C) hconv_exp hconv_neg
      hmono)
  simpa [C, Function.comp] using! hcomp

/-- The top extension of `exp(-sqrt(x₀ * x₁))` from the nonnegative orthant is convex. -/
private lemma convexFunctionOn_exp_neg_sqrt_mul_topExtension :
    ConvexFunctionOn (Set.univ : Set (Fin 2 → Real))
      (fun x =>
        if 0 ≤ x 0 ∧ 0 ≤ x 1 then
          (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
        else
          (⊤ : EReal)) := by
  classical
  let C : Set (Fin 2 → Real) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  have hconv : ConvexOn ℝ C (fun x => Real.exp (-(Real.sqrt (x 0 * x 1)))) := by
    simpa [C] using convexOn_exp_neg_sqrt_mul_nonneg
  have hconv_on :=
    convexFunctionOn_univ_if_top (C := C)
      (g := fun x => Real.exp (-(Real.sqrt (x 0 * x 1)))) hconv
  convert hconv_on using 1
  funext x
  by_cases hx : 0 ≤ x 0 ∧ 0 ≤ x 1 <;> simp [C, hx]

/-- The top extension of `exp(-sqrt(x₀ * x₁))` from the nonnegative orthant is proper convex. -/
private lemma proper_exp_neg_sqrt_mul_topExtension :
    ProperConvexFunctionOn (Set.univ : Set (Fin 2 → Real))
      (fun x =>
        if 0 ≤ x 0 ∧ 0 ≤ x 1 then
          (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
        else
          (⊤ : EReal)) := by
  classical
  have hconv_on :
      ConvexFunctionOn (Set.univ : Set (Fin 2 → Real))
        (fun x =>
          if 0 ≤ x 0 ∧ 0 ≤ x 1 then
            (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
          else
            (⊤ : EReal)) := convexFunctionOn_exp_neg_sqrt_mul_topExtension
  have hne :
      Set.Nonempty
        (epigraph (Set.univ : Set (Fin 2 → Real))
          (fun x =>
            if 0 ≤ x 0 ∧ 0 ≤ x 1 then
              (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
            else
              (⊤ : EReal))) := by
    refine ⟨((fun _ : Fin 2 => (0 : Real)), (1 : Real)), ?_⟩
    have hmem : (fun _ : Fin 2 => (0 : Real)) ∈ (Set.univ : Set (Fin 2 → Real)) := by simp
    have hle :
        (if 0 ≤ (0 : Real) ∧ 0 ≤ (0 : Real) then
          (Real.exp (-(Real.sqrt ((0 : Real) * (0 : Real)))) : EReal)
        else
          (⊤ : EReal)) ≤ (1 : EReal) := by
      simp
    exact ⟨hmem, hle⟩
  have hbot :
      ∀ x ∈ (Set.univ : Set (Fin 2 → Real)),
        (if 0 ≤ x 0 ∧ 0 ≤ x 1 then
          (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
        else
          (⊤ : EReal)) ≠ (⊥ : EReal) := by
    intro x hx
    by_cases hx0 : 0 ≤ x 0 ∧ 0 ≤ x 1
    · simp [hx0]
    · simp [hx0]
  exact ⟨hconv_on, hne, hbot⟩

/-- The top extension of `exp(-sqrt(x₀ * x₁))` from the nonnegative orthant is lower semicontinuous. -/
private lemma lowerSemicontinuous_exp_neg_sqrt_mul_topExtension :
    LowerSemicontinuous
      (fun x : Fin 2 → Real =>
        if 0 ≤ x 0 ∧ 0 ≤ x 1 then
          (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
        else
          (⊤ : EReal)) := by
  classical
  refine (lowerSemicontinuous_iff_isClosed_real_sublevelSets
    (fun x : Fin 2 → Real =>
      if 0 ≤ x 0 ∧ 0 ≤ x 1 then
        (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
      else
        (⊤ : EReal))).2 ?_
  intro α
  let C : Set (Fin 2 → Real) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  let g : (Fin 2 → Real) → Real := fun x => Real.exp (-(Real.sqrt (x 0 * x 1)))
  have hset :
      {x | (if 0 ≤ x 0 ∧ 0 ≤ x 1 then (g x : EReal) else (⊤ : EReal)) ≤ (α : EReal)} =
        C ∩ {x | g x ≤ α} := by
    ext x; by_cases hx : 0 ≤ x 0 ∧ 0 ≤ x 1
    · simp [C, g, hx, EReal.coe_le_coe_iff]
    · simp [C, g, hx]
  have hclosed0 : IsClosed {x : Fin 2 → Real | 0 ≤ x 0} := by
    simpa using (isClosed_le continuous_const (continuous_apply 0))
  have hclosed1 : IsClosed {x : Fin 2 → Real | 0 ≤ x 1} := by
    simpa using (isClosed_le continuous_const (continuous_apply 1))
  have hclosedC : IsClosed C := by
    simpa [C, Set.ofPred_and] using hclosed0.inter hclosed1
  have hcont_mul : Continuous (fun x : Fin 2 → Real => x 0 * x 1) :=
    (continuous_apply 0).mul (continuous_apply 1)
  have hcont_sqrt :
      Continuous (fun x : Fin 2 → Real => Real.sqrt (x 0 * x 1)) :=
    Real.continuous_sqrt.comp hcont_mul
  have hcont_neg :
      Continuous (fun x : Fin 2 → Real => -(Real.sqrt (x 0 * x 1))) := hcont_sqrt.neg
  have hcont_g : Continuous g := Real.continuous_exp.comp hcont_neg
  have hclosed_sub : IsClosed {x | g x ≤ α} := by
    simpa [g] using (isClosed_le hcont_g continuous_const)
  have hclosed_inter : IsClosed (C ∩ {x | g x ≤ α}) := hclosedC.inter hclosed_sub
  change IsClosed {x | (if 0 ≤ x 0 ∧ 0 ≤ x 1 then (g x : EReal) else ⊤) ≤ (α : EReal)}
  rw [hset]
  exact hclosed_inter

/-- The nonnegative-orthant function `exp(-sqrt(x₀ * x₁))`, extended by `⊤`, is closed
proper convex. Its height-preserving epigraph projection onto the first coordinate is
not closed, and the three-branch projected value function is not lower semicontinuous at zero. -/
theorem expNegSqrtMul_projection_counterexample :
    let h : (Fin 2 → Real) → EReal :=
      fun x =>
        if 0 ≤ x 0 ∧ 0 ≤ x 1 then
          (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
        else
          (⊤ : EReal)
    let A : (Fin 2 → Real) → Real := fun x => x 0
    let B : (Fin 2 → Real) × Real → Real × Real := fun p => (A p.1, p.2)
    let Ah : Real → EReal :=
      fun xi1 =>
        if 0 < xi1 then (0 : EReal) else if xi1 = 0 then (1 : EReal) else (⊤ : EReal)
    ERealFunction.ClosedConvexFunction h ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin 2 → Real)) h ∧
      ¬ IsClosed (Set.image B (epigraph (Set.univ : Set (Fin 2 → Real)) h)) ∧
      ¬ LowerSemicontinuousAt Ah 0 := by
  classical
  simp
  set h : (Fin 2 → Real) → EReal :=
      fun x =>
        if 0 ≤ x 0 ∧ 0 ≤ x 1 then
          (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
        else
          (⊤ : EReal) with h_def
  set A : (Fin 2 → Real) → Real := fun x => x 0 with A_def
  set B : (Fin 2 → Real) × Real → Real × Real := fun p => (A p.1, p.2) with B_def
  set Ah : Real → EReal :=
      fun xi1 =>
        if 0 < xi1 then (0 : EReal) else if xi1 = 0 then (1 : EReal) else (⊤ : EReal) with Ah_def
  have hnot :
      ¬ IsClosed (Set.image B (epigraph (Set.univ : Set (Fin 2 → Real)) h)) ∧
        ¬ LowerSemicontinuousAt Ah 0 := by
    simpa [h_def, A_def, B_def, Ah_def] using (image_epigraph_not_closed_and_Ah_not_lsc)
  refine ⟨?_, ?_, hnot.1, hnot.2⟩
  · have hconv_on : ConvexFunctionOn (Set.univ : Set (Fin 2 → Real)) h := by
      simpa [h_def] using convexFunctionOn_exp_neg_sqrt_mul_topExtension
    have hconv : ConvexFunction h := by
      simpa [ConvexFunction] using hconv_on
    have hlsc : LowerSemicontinuous h := by
      simpa [h_def] using lowerSemicontinuous_exp_neg_sqrt_mul_topExtension
    exact ⟨hconv, hlsc⟩
  · simpa [h_def] using proper_exp_neg_sqrt_mul_topExtension


/-- The first-coordinate fiber infimum of the top-extended orthant function
`exp(-sqrt(x₀ * x₁))` is zero on positive inputs, one at zero, and `⊤` on negative inputs. -/
theorem fiberInfimum_expNegSqrtMul_fst :
    let h : (Fin 2 → Real) → EReal :=
      fun x =>
        if 0 ≤ x 0 ∧ 0 ≤ x 1 then
          (Real.exp (-(Real.sqrt (x 0 * x 1))) : EReal)
        else
          (⊤ : EReal)
    let A : (Fin 2 → Real) → Real := fun x => x 0
    let Ah : Real → EReal :=
      fun xi1 =>
        if 0 < xi1 then (0 : EReal) else if xi1 = 0 then (1 : EReal) else (⊤ : EReal)
    fiberInfimum A h = Ah := by
  intro h A Ah
  funext y
  change fiberInfimum A h y = if 0 < y then 0 else if y = 0 then 1 else ⊤
  have hbound (b : EReal) (hb : ∀ x, A x = y → b ≤ h x) : b ≤ fiberInfimum A h y := by
    rw [fiberInfimum_apply]
    exact le_sInf fun _ ⟨x, hx, hr⟩ => hr.symm ▸ hb x hx
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [ite_eq_right hy.not_gt, ite_eq_right hy.ne]
    apply top_unique
    apply hbound
    intro x hx
    change x 0 = y at hx
    simp [h, hx, hy.not_ge]
  · rw [ite_eq_right (lt_irrefl 0), ite_eq_left rfl]
    apply le_antisymm
    · have hle := fiberInfimum_le_of_eq A h (x := fun _ => 0) (q := 0) rfl
      simpa [h] using hle
    · apply hbound
      intro x hx
      change x 0 = 0 at hx
      by_cases hx1 : 0 ≤ x 1 <;> simp [h, hx, hx1]
  · rw [ite_eq_left hy]
    apply le_antisymm
    · have hle (n : ℕ) : fiberInfimum A h y ≤ (Real.exp (-(n : ℝ)) : EReal) := by
        let x : Fin 2 → ℝ := fun i => if i = 0 then y else (n : ℝ)^2 / y
        have hx0 : x 0 = y := by simp [x]
        have hx1 : x 1 = (n : ℝ)^2 / y := by simp [x]
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hmul : x 0 * x 1 = (n : ℝ)^2 := by
          rw [hx0, hx1, mul_div_cancel₀ _ hy.ne']
        have hsqrt : Real.sqrt (x 0 * x 1) = (n : ℝ) := by
          rw [hmul, Real.sqrt_sq_eq_abs, abs_of_nonneg hn]
        have hx1nonneg : 0 ≤ x 1 := by
          rw [hx1]
          exact div_nonneg (sq_nonneg _) hy.le
        have hx0nonneg : 0 ≤ x 0 := hx0.symm ▸ hy.le
        have hxnonneg : 0 ≤ x 0 ∧ 0 ≤ x 1 := ⟨hx0nonneg, hx1nonneg⟩
        simpa only [h, ite_eq_left hxnonneg, hsqrt] using
          (fiberInfimum_le_of_eq A h (x := x) (q := y) hx0)
      have hlim : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (𝓝 (0 : ℝ)) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
      have hlim' : Filter.Tendsto (fun n : ℕ => (Real.exp (-(n : ℝ)) : EReal))
          Filter.atTop (𝓝 (0 : EReal)) := by
        rw [← EReal.coe_zero]
        exact continuous_coe_real_ereal.continuousAt.tendsto.comp hlim
      exact ge_of_tendsto' hlim' hle
    · apply hbound
      intro x _
      by_cases hx : 0 ≤ x 0 ∧ 0 ≤ x 1
      · simpa [h, hx] using (Real.exp_pos (-(Real.sqrt (x 0 * x 1)))).le
      · simp [h, hx]

/-- The closed convex reciprocal epigraph on the positive real ray has a nonclosed
first-coordinate projection, equal to the open positive ray. -/
theorem reciprocalEpigraph_projection_counterexample :
    let C : Set (Fin 2 → Real) := {x | 0 < x 0 ∧ x 1 ≥ (x 0)⁻¹}
    let A : (Fin 2 → Real) → Real := fun x => x 0
    IsClosed C ∧ Convex Real C ∧ ¬ IsClosed (Set.image A C) := by
  intro C A
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hC : C = e ⁻¹' reciprocalEpigraph := by
    ext x
    change (0 < x 0 ∧ x 1 ≥ (x 0)⁻¹) ↔ (x 0, x 1) ∈ reciprocalEpigraph
    rw [mem_reciprocalEpigraph_iff]
    simp only [one_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [hC]
    exact isClosed_reciprocalEpigraph.preimage e.continuous
  · rw [hC]
    exact convex_reciprocalEpigraph.linear_preimage e.toLinearEquiv.toLinearMap
  · have hswap (p : ℝ × ℝ) : p.swap ∈ reciprocalEpigraph ↔ p ∈ reciprocalEpigraph := by
      rw [← hyperbolicRegion_eq_reciprocalEpigraph, mem_hyperbolicRegion_iff,
        mem_hyperbolicRegion_iff]
      simp only [Prod.fst_swap, Prod.snd_swap, mul_comm p.2 p.1, and_left_comm]
    have himage : Set.image A C = Prod.snd '' reciprocalEpigraph := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(e x).swap, (hswap (e x)).2 ?_, rfl⟩
        rw [hC] at hx
        exact hx
      · rintro ⟨p, hp, rfl⟩
        refine ⟨e.symm p.swap, ?_, ?_⟩
        · rw [hC]
          change e (e.symm p.swap) ∈ reciprocalEpigraph
          rw [e.apply_symm_apply]
          exact (hswap p).2 hp
        · change (e (e.symm p.swap)).1 = p.2
          rw [e.apply_symm_apply]
          rfl
    rw [himage, snd_image_reciprocalEpigraph]
    intro hclosed
    have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact Set.mem_Ici.mpr (le_refl (0 : ℝ))
    rw [hclosed.closure_eq] at hzero
    exact (lt_irrefl (0 : ℝ)) (Set.mem_Ioi.mp hzero)

end ReasLib.Analysis.Convex
