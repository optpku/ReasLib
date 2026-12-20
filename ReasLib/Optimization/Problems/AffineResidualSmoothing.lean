/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.BoxSmoothing
public import ReasLib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Smoothing absolute affine residuals

The maximum and sum of absolute affine residuals define two optimization
objectives, with values given by infima over a prescribed set. The simplex
construction records an entropy expression as a scaled log-mean of paired
exponentials. On a box, a row-norm-weighted quadratic penalty gives a separable
sum of scalar suprema with arguments `|a j x - b j| / ‖a j‖`. The sum of the row
norms also bounds the signed unit-sphere coupling.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 6.
-/

@[expose] public section

open scoped BigOperators

namespace AffineResidual

/-- The infimum over `Q1` of the maximum absolute affine residual `|a j x - b j|`. -/
noncomputable def maxAbsValue {E1 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] (m : ℕ) (Q1 : Set E1)
    (a : Fin m → E1 →L[ℝ] ℝ) (b : Fin m → ℝ) : ℝ :=
  let f : E1 → ℝ :=
    fun x => sSup ((fun j => |a j x - b j|) '' (Set.univ : Set (Fin m)))
  sInf (f '' Q1)

/-- The radius defined as a supremum of norms is nonnegative. -/
private lemma radius_nonneg (n : ℕ) (Q1 : Set (Fin n → ℝ)) :
    0 ≤ sSup ((fun x => ‖x‖) '' Q1) := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg x

/-- The scalar threshold formed from the feasible-set radius, signed unit-sphere pairing
supremum and square root of the log of the simplex dimension is nonnegative for positive `ε`. -/
private lemma entropyThreshold_nonneg (n m : ℕ) (Q1 : Set (Fin n → ℝ))
    (hatA' : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin (2 * m) → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    let rbar : ℝ := sSup ((fun x => ‖x‖) '' Q1)
    let maxAj : ℝ := LinearMap.unitSpherePairingSup hatA'
    0 ≤ (2 * Real.sqrt 2) * rbar * maxAj * Real.sqrt (Real.log (2 * m : ℝ)) * (1 / ε) := by
  classical
  intro rbar maxAj
  have hrbar : 0 ≤ rbar := by
    simpa [rbar] using radius_nonneg (n := n) (Q1 := Q1)
  have hmaxAj : 0 ≤ maxAj := by
    simpa [maxAj] using LinearMap.unitSpherePairingSup_nonneg hatA'
  have hsqrt : 0 ≤ Real.sqrt (Real.log (2 * m : ℝ)) := by
    exact Real.sqrt_nonneg _
  have hε' : 0 ≤ (1 / ε) := by
    exact le_of_lt (one_div_pos.mpr hε)
  have hconst : 0 ≤ (2 * Real.sqrt 2 : ℝ) := by
    have h2 : 0 ≤ (2 : ℝ) := by norm_num
    exact mul_nonneg h2 (Real.sqrt_nonneg _)
  have h01 : 0 ≤ (2 * Real.sqrt 2) * rbar := mul_nonneg hconst hrbar
  have h02 : 0 ≤ (2 * Real.sqrt 2) * rbar * maxAj := mul_nonneg h01 hmaxAj
  have h03 :
      0 ≤ (2 * Real.sqrt 2) * rbar * maxAj * Real.sqrt (Real.log (2 * m : ℝ)) :=
    mul_nonneg h02 hsqrt
  exact mul_nonneg h03 hε'

/-- The natural floor of a nonnegative real is bounded above by that real. -/
private lemma exists_nat_le {C : ℝ} (hC : 0 ≤ C) :
    ∃ N : ℕ, (N : ℝ) ≤ C := by
  exact ⟨⌊C⌋₊, Nat.floor_le hC⟩

/-- For the simplex payoff from `hatA` and `hatb`, record the supremum formula, the two unit
convexity parameters, half the squared feasible-set radius, and the logarithm of the simplex
dimension. The signed unit-sphere pairing supremum enters the scalar upper bound on a natural
number. The separately specified entropy expression is the log-mean of the two-exponential
averages of the scaled scores `a j x + b j`, multiplied by `μ`. -/
theorem entropy_formula_and_threshold (n m : ℕ) (Q1 : Set (Fin n → ℝ))
    (a : Fin m → Module.Dual ℝ (Fin n → ℝ)) (b : Fin m → ℝ)
    (hatA : (Fin n → ℝ) →L[ℝ] ((Fin (2 * m) → ℝ) →L[ℝ] ℝ))
    (hatb : (Fin (2 * m) → ℝ) → ℝ) (μ ε : ℝ) (hε : 0 < ε) :
    let rbar : ℝ := sSup ((fun x => ‖x‖) '' Q1)
    let σ1 : ℝ := 1
    let σ2 : ℝ := 1
    let D1 : ℝ := (1 / 2 : ℝ) * rbar ^ (2 : ℕ)
    let D2 : ℝ := Real.log (2 * m : ℝ)
    let f : (Fin n → ℝ) → ℝ :=
      fun x => sSup ((fun u => hatA x u - hatb u) '' (standardSimplex ℝ (Fin (2 * m))))
    let hatA' : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin (2 * m) → ℝ) :=
      (ContinuousLinearMap.coeLM ℝ).comp hatA.toLinearMap
    let maxAj : ℝ := LinearMap.unitSpherePairingSup hatA'
    let ξ : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * (Real.exp τ + Real.exp (-τ))
    let fbar : (Fin n → ℝ) → ℝ :=
      fun x =>
        μ * Real.log ((1 / (m : ℝ)) * ∑ j, ξ ((a j x + b j) / μ))
    (∀ x, f x = sSup ((fun u => hatA x u - hatb u) '' (standardSimplex ℝ (Fin (2 * m))))) ∧
      σ1 = 1 ∧
      σ2 = 1 ∧
      D1 = (1 / 2 : ℝ) * rbar ^ (2 : ℕ) ∧
      D2 = Real.log (2 * m : ℝ) ∧
      LinearMap.unitSpherePairingSup hatA' = maxAj ∧
      (∃ N : ℕ,
        (N : ℝ) ≤
          (2 * Real.sqrt 2) * rbar * maxAj * Real.sqrt (Real.log (2 * m : ℝ)) * (1 / ε)) ∧
      (∀ x,
        fbar x =
          μ * Real.log ((1 / (m : ℝ)) * ∑ j, ξ ((a j x + b j) / μ))) := by
  classical
  dsimp
  refine And.intro ?_ ?_
  · intro x
    rfl
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro ?_ ?_
  · let rbar : ℝ := sSup ((fun x => ‖x‖) '' Q1)
    let hatA' : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin (2 * m) → ℝ) :=
      (ContinuousLinearMap.coeLM ℝ).comp hatA.toLinearMap
    let maxAj : ℝ := LinearMap.unitSpherePairingSup hatA'
    have hC :
        0 ≤ (2 * Real.sqrt 2) * rbar * maxAj * Real.sqrt (Real.log (2 * m : ℝ)) *
          (1 / ε) := by
      simpa [rbar, maxAj] using
        (entropyThreshold_nonneg (n := n) (m := m) (Q1 := Q1)
          (hatA' := hatA') (hε := hε))
    exact
      exists_nat_le
        (C :=
          (2 * Real.sqrt 2) * rbar * maxAj * Real.sqrt (Real.log (2 * m : ℝ)) * (1 / ε)) hC
  · intro x
    rfl

/-- The infimum over `Q1` of the sum of the absolute affine residuals `|a j x - b j|`. -/
noncomputable def sumAbsValue {E1 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] (m : ℕ) (Q1 : Set E1) (a : Fin m → E1 →L[ℝ] ℝ)
    (b : Fin m → ℝ) : ℝ :=
  let f : E1 → ℝ := fun x => ∑ j, |a j x - b j|
  sInf (f '' Q1)

/-- With the supplied row representation and linear penalty, the box maximand is a sum
of affine residuals times their box coordinates minus the weighted quadratic penalties. -/
private lemma boxSmoothed_apply_sum {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    (m : ℕ) (a : Fin m → E1 →L[ℝ] ℝ) (b : Fin m → ℝ)
    (A : E1 →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ)) (phihat : (Fin m → ℝ) → ℝ) (μ : ℝ)
    (hA : ∀ x u, A x u = ∑ j, u j * a j x)
    (hphihat : ∀ u, phihat u = ∑ j, b j * u j) (x : E1) :
    let Q2 : Set (Fin m → ℝ) := { u | ∀ j, |u j| ≤ 1 }
    let d2 : (Fin m → ℝ) → ℝ :=
      fun u => (1 / 2 : ℝ) * ∑ j : Fin m, ‖a j‖ * (u j) ^ (2 : ℕ)
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    fμ x =
      sSup
        ((fun u : Fin m → ℝ =>
              Finset.univ.sum (fun j : Fin m =>
                (u j) * (a j x - b j) -
                  (1 / 2 : ℝ) * μ * ‖a j‖ * (u j) ^ (2 : ℕ))) '' Q2) := by
  classical
  intro Q2 d2 fμ
  change sSup ((fun u => A x u - phihat u - μ * d2 u) '' Q2) = _
  apply congrArg sSup
  apply congrArg (fun g : (Fin m → ℝ) → ℝ => g '' Q2)
  funext u
  rw [hA, hphihat]
  change (∑ j, u j * a j x) - (∑ j, b j * u j) -
    μ * ((1 / 2 : ℝ) * ∑ j, ‖a j‖ * (u j) ^ (2 : ℕ)) = _
  rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The supremum of the separable residual quadratic over the coordinatewise unit box
is the sum of its scalar suprema on `[-1, 1]`. -/
private lemma sSup_sum_box {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    (m : ℕ) (a : Fin m → E1 →L[ℝ] ℝ) (b : Fin m → ℝ) (μ : ℝ) (x : E1) :
    let Q2 : Set (Fin m → ℝ) := { u | ∀ j, |u j| ≤ 1 }
    sSup
        ((fun u : Fin m → ℝ =>
              Finset.univ.sum (fun j : Fin m =>
                (u j) * (a j x - b j) -
                  (1 / 2 : ℝ) * μ * ‖a j‖ * (u j) ^ (2 : ℕ))) '' Q2) =
      Finset.univ.sum (fun j : Fin m =>
        sSup
          ((fun t =>
              t * (a j x - b j) -
                (1 / 2 : ℝ) * μ * ‖a j‖ * t ^ (2 : ℕ)) '' Set.Icc (-1 : ℝ) 1)) := by
  classical
  intro Q2
  set g : Fin m → ℝ → ℝ :=
    fun j t => t * (a j x - b j) - (1 / 2 : ℝ) * μ * ‖a j‖ * t ^ (2 : ℕ)
  have hcont : ∀ j, Continuous (g j) := by
    intro j
    continuity
  have hBdd : ∀ j, BddAbove ((fun t => g j t) '' Set.Icc (-1 : ℝ) 1) := by
    intro j
    simpa using (isCompact_Icc.image (hcont j)).bddAbove
  have hne_Q2 : ((fun u : Fin m → ℝ => ∑ j : Fin m, g j (u j)) '' Q2).Nonempty := by
    refine ⟨(fun u : Fin m → ℝ => ∑ j : Fin m, g j (u j)) 0, ?_⟩
    refine ⟨0, ?_, rfl⟩
    intro j
    simp
  have hsum_le :
      ∀ u ∈ Q2,
        (∑ j : Fin m, g j (u j)) ≤
          ∑ j : Fin m, sSup ((fun t => g j t) '' Set.Icc (-1 : ℝ) 1) := by
    intro u hu
    refine Finset.sum_le_sum ?_
    intro j hj
    have huj : u j ∈ Set.Icc (-1 : ℝ) 1 := (abs_le).1 (hu j)
    have hmem :
        g j (u j) ∈ ((fun t => g j t) '' Set.Icc (-1 : ℝ) 1) :=
      ⟨u j, huj, rfl⟩
    exact le_csSup (hBdd j) hmem
  have hBdd_F : BddAbove ((fun u : Fin m → ℝ => ∑ j : Fin m, g j (u j)) '' Q2) := by
    refine ⟨∑ j : Fin m, sSup ((fun t => g j t) '' Set.Icc (-1 : ℝ) 1), ?_⟩
    intro y hy
    rcases hy with ⟨u, hu, rfl⟩
    exact hsum_le u hu
  have hupper :
      sSup ((fun u : Fin m → ℝ => ∑ j : Fin m, g j (u j)) '' Q2) ≤
        ∑ j : Fin m, sSup ((fun t => g j t) '' Set.Icc (-1 : ℝ) 1) := by
    refine csSup_le hne_Q2 ?_
    intro y hy
    rcases hy with ⟨u, hu, rfl⟩
    exact hsum_le u hu
  -- pick coordinatewise maximizers
  have hIcc_ne : (Set.Icc (-1 : ℝ) 1).Nonempty := by
    refine ⟨0, by simp⟩
  have hmax :
      ∀ j,
        ∃ t ∈ Set.Icc (-1 : ℝ) 1,
          sSup ((fun t => g j t) '' Set.Icc (-1 : ℝ) 1) = g j t := by
    intro j
    have hcontOn : ContinuousOn (g j) (Set.Icc (-1 : ℝ) 1) :=
      (hcont j).continuousOn
    exact
      IsCompact.exists_sSup_image_eq (s := Set.Icc (-1 : ℝ) 1) isCompact_Icc hIcc_ne hcontOn
  choose t ht_mem ht_eq using hmax
  let uStar : Fin m → ℝ := fun j => t j
  have huStar : uStar ∈ Q2 := by
    intro j
    exact (abs_le).2 (ht_mem j)
  have hsum_eq :
      (∑ j : Fin m, sSup ((fun t => g j t) '' Set.Icc (-1 : ℝ) 1)) =
        ∑ j : Fin m, g j (uStar j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp [uStar, ht_eq j]
  have hmem :
      (∑ j : Fin m, g j (uStar j)) ∈ ((fun u : Fin m → ℝ => ∑ j : Fin m, g j (u j)) '' Q2) :=
    ⟨uStar, huStar, rfl⟩
  have hlower :
      (∑ j : Fin m, sSup ((fun t => g j t) '' Set.Icc (-1 : ℝ) 1)) ≤
        sSup ((fun u : Fin m → ℝ => ∑ j : Fin m, g j (u j)) '' Q2) := by
    have hle :
        (∑ j : Fin m, g j (uStar j)) ≤
          sSup ((fun u : Fin m → ℝ => ∑ j : Fin m, g j (u j)) '' Q2) :=
      le_csSup hBdd_F hmem
    simpa [hsum_eq] using hle
  exact le_antisymm hupper hlower

/-- For a finite row representation of a continuous linear coupling, its signed
unit-sphere pairing supremum is at most the sum of the row norms when the coordinate space
carries its supremum norm. -/
lemma unitSpherePairingSup_le_sum_norm {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [FiniteDimensional ℝ E1] (m : ℕ) (a : Fin m → E1 →L[ℝ] ℝ)
    (A : E1 →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ))
    (hA : ∀ x u, A x u = ∑ j, u j * a j x) :
    let D : ℝ := ∑ j : Fin m, ‖a j‖
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ (Fin m → ℝ) :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    LinearMap.unitSpherePairingSup A' ≤ D := by
  classical
  intro D A'
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg (fun j _ => norm_nonneg (a j))
  unfold LinearMap.unitSpherePairingSup
  refine Real.sSup_le ?_ hD_nonneg
  rintro _ ⟨x, u, hx, hu, rfl⟩
  change A x u ≤ D
  rw [hA]
  calc
    (∑ j : Fin m, u j * a j x) ≤ |∑ j : Fin m, u j * a j x| := le_abs_self _
    _ ≤ ∑ j : Fin m, |u j * a j x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ D := by
      refine Finset.sum_le_sum ?_
      intro j _
      have huj : |u j| ≤ 1 := by
        have hcoord := (pi_norm_le_iff_of_nonneg (x := u) (by norm_num : (0 : ℝ) ≤ 1)).mp hu.le j
        simpa only [Real.norm_eq_abs] using hcoord
      have haj : |a j x| ≤ ‖a j‖ := by
        simpa only [Real.norm_eq_abs, hx, mul_one] using (a j).le_opNorm x
      rw [abs_mul]
      exact (mul_le_mul huj haj (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The scalar box threshold bounds a natural number when `ε` is positive and the
sum `D` of the row norms is nonnegative. -/
private lemma exists_nat_le_boxThreshold (D D1 σ1 ε : ℝ) (hε : 0 < ε) (hD : 0 ≤ D) :
    ∃ N : ℕ, (N : ℝ) ≤ (2 / ε) * Real.sqrt (2 * D1 / σ1) * D := by
  have hC : 0 ≤ (2 / ε) * Real.sqrt (2 * D1 / σ1) * D := by
    have hdiv : 0 ≤ (2 / ε) := by
      exact div_nonneg (by norm_num) (le_of_lt hε)
    have hsqrt : 0 ≤ Real.sqrt (2 * D1 / σ1) := by
      exact Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg hdiv hsqrt) hD
  exact exists_nat_le (C := (2 / ε) * Real.sqrt (2 * D1 / σ1) * D) hC

/-- For a box coupling and linear penalty given by the rows and offsets, with positive row
norms, the weighted quadratic smoothing is a sum of scalar suprema. Each scalar argument
is the absolute residual divided by its row norm. The diameter parameter is half the sum
of the row norms, which also bounds the signed unit-sphere pairing supremum for the
supremum norm on the coordinate space. For positive `ε`, the scalar box threshold bounds a
natural number. -/
theorem boxSmoothing_formula_and_bound {E1 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] (m : ℕ)
    (a : Fin m → E1 →L[ℝ] ℝ) (b : Fin m → ℝ)
    (A : E1 →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ)) (phihat : (Fin m → ℝ) → ℝ)
    (μ σ1 D1 ε : ℝ) (hε : 0 < ε) (hpos : ∀ j, 0 < ‖a j‖)
    (hA : ∀ x u, A x u = ∑ j, u j * a j x)
    (hphihat : ∀ u, phihat u = ∑ j, b j * u j) :
    let Q2 : Set (Fin m → ℝ) := { u | ∀ j, |u j| ≤ 1 }
    let d2 : (Fin m → ℝ) → ℝ :=
      fun u => (1 / 2 : ℝ) * ∑ j : Fin m, ‖a j‖ * (u j) ^ (2 : ℕ)
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let ψμ : ℝ → ℝ :=
      fun τ =>
        sSup
          ((fun γ => γ * τ - (1 / 2 : ℝ) * μ * γ ^ (2 : ℕ)) '' (Set.Icc (0 : ℝ) 1))
    let D : ℝ := ∑ j : Fin m, ‖a j‖
    let D2 : ℝ := (1 / 2 : ℝ) * D
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ (Fin m → ℝ) :=
      (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    (∀ x,
        fμ x =
          ∑ j : Fin m, ‖a j‖ * ψμ (|a j x - b j| / ‖a j‖)) ∧
      D2 = (1 / 2 : ℝ) * D ∧
      LinearMap.unitSpherePairingSup A' ≤ D ∧
      ∃ N : ℕ, (N : ℝ) ≤ (2 / ε) * Real.sqrt (2 * D1 / σ1) * D := by
  classical
  intro Q2 d2 fμ ψμ D D2 A'
  refine And.intro ?_ ?_
  · intro x
    have h_unfold :
        fμ x =
          sSup
            ((fun u : Fin m → ℝ =>
                  Finset.univ.sum (fun j : Fin m =>
                    (u j) * (a j x - b j) -
                      (1 / 2 : ℝ) * μ * ‖a j‖ * (u j) ^ (2 : ℕ))) '' Q2) := by
      simpa [Q2, d2, fμ] using
        (boxSmoothed_apply_sum (m := m) (a := a) (b := b) (A := A) (phihat := phihat) (μ := μ)
          (hA := hA) (hphihat := hphihat) (x := x))
    have h_sep :
        sSup
            ((fun u : Fin m → ℝ =>
                  Finset.univ.sum (fun j : Fin m =>
                    (u j) * (a j x - b j) -
                      (1 / 2 : ℝ) * μ * ‖a j‖ * (u j) ^ (2 : ℕ))) '' Q2) =
          Finset.univ.sum (fun j : Fin m =>
            sSup
              ((fun t =>
                    t * (a j x - b j) -
                      (1 / 2 : ℝ) * μ * ‖a j‖ * t ^ (2 : ℕ)) '' Set.Icc (-1 : ℝ) 1)) := by
      simpa [Q2] using
        (sSup_sum_box (m := m) (a := a) (b := b) (μ := μ) (x := x))
    have hpsi :
        ∀ j,
          sSup
              ((fun t =>
                    t * (a j x - b j) -
                      (1 / 2 : ℝ) * μ * ‖a j‖ * t ^ (2 : ℕ)) '' Set.Icc (-1 : ℝ) 1) =
            ‖a j‖ * ψμ (|a j x - b j| / ‖a j‖) := by
      intro j
      have hc : 0 < ‖a j‖ := hpos j
      simpa [ψμ] using
        (ReasLib.Analysis.Convex.BoxSmoothing.sSup_quadratic_Icc_eq_scaled (μ := μ) (τ := a j x - b j) (c := ‖a j‖) hc)
    calc
      fμ x =
          sSup
            ((fun u : Fin m → ℝ =>
                  Finset.univ.sum (fun j : Fin m =>
                    (u j) * (a j x - b j) -
                      (1 / 2 : ℝ) * μ * ‖a j‖ * (u j) ^ (2 : ℕ))) '' Q2) := h_unfold
      _ =
          Finset.univ.sum (fun j : Fin m =>
            sSup
              ((fun t =>
                    t * (a j x - b j) -
                      (1 / 2 : ℝ) * μ * ‖a j‖ * t ^ (2 : ℕ)) '' Set.Icc (-1 : ℝ) 1)) := h_sep
      _ = Finset.univ.sum (fun j : Fin m =>
            ‖a j‖ * ψμ (|a j x - b j| / ‖a j‖)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        exact hpsi j
  · refine And.intro rfl ?_
    refine And.intro ?_ ?_
    · simpa using
        (unitSpherePairingSup_le_sum_norm (m := m) (a := a) (A := A) (hA := hA))
    · have hD_nonneg : 0 ≤ D := by
        have : ∀ j, 0 ≤ ‖a j‖ := by intro j; exact norm_nonneg _
        simpa [D] using (Finset.sum_nonneg (fun j _ => this j))
      exact exists_nat_le_boxThreshold (D := D) (D1 := D1) (σ1 := σ1) (ε := ε) hε hD_nonneg

end AffineResidual
