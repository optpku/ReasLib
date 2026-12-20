/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.ConstrainedModel
public import ReasLib.Analysis.Convex.ProxRegularizer
public import ReasLib.Optimization.Algorithms.WeightSequence
import ReasLib.LinearAlgebra.AffineMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.Analysis.Convex.StrongConvex

/-! # Proximal estimate sequences -/

@[expose] public section

namespace ReasLib.Optimization

/-- The proximal estimate objective is `(L / σ) * d` plus the weighted sum of the affine
models at the feasible iterates from index zero through `k`. -/
noncomputable def proxEstimateObjective {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (f d : E → ℝ) (L σ : ℝ) (α : ℕ → ℝ)
    (xSeq : ℕ → Q) (k : ℕ) : E → ℝ :=
  fun z =>
    (L / σ) * d z +
      Finset.sum (Finset.range (k + 1)) (fun i =>
        let xi : E := xSeq i
        α i * (f xi + ((fderiv ℝ f xi).toLinearMap) (z - xi)))

/-- The infimum of the proximal estimate objective over the feasible set at index `k`. -/
noncomputable def proxEstimateValue {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (f d : E → ℝ) (L σ : ℝ) (α : ℕ → ℝ)
    (xSeq : ℕ → Q) (k : ℕ) : ℝ :=
  sInf (proxEstimateObjective Q f d L σ α xSeq k '' Q)

/-- The accumulated weight through `k` times the objective at `ySeq k` is bounded above
by the infimum of the proximal estimate objective on the feasible set. -/
def ProxEstimateBound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (f d : E → ℝ) (L σ : ℝ) (α : ℕ → ℝ)
    (xSeq : ℕ → Q) (ySeq : ℕ → Q) (k : ℕ) : Prop :=
  accumulatedWeights α k * f (ySeq k) ≤ proxEstimateValue Q f d L σ α xSeq k

/-- For positive `L` and `σ`, a normalized center of a strongly convex regularizer
gives a scaled quadratic lower bound with weight `α 0 ∈ (0, 1]`. -/
private lemma initialQuadratic_le_scaledProx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {d : E → ℝ} {σ L : ℝ} (α : ℕ → ℝ) {x0 : E}
    (hconv : StrongConvexOn Q σ d) (hx0 : NesterovIsProxCenter Q d x0)
    (hσ : 0 < σ) (hL : 0 < L) (hα0 : α 0 ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ z ∈ Q,
      (α 0) * ((L / 2) * ‖z - x0‖ ^ 2) ≤ (L / σ) * d z := by
  intro z hz
  have hprox : (1 / 2 : ℝ) * σ * ‖z - x0‖ ^ 2 ≤ d z := by
    simpa [ge_iff_le] using
      (hx0.lower_bound hconv z hz)
  have hLσ_nonneg : 0 ≤ L / σ := by
    exact div_nonneg (le_of_lt hL) (le_of_lt hσ)
  have hscaled :
      (L / σ) * ((1 / 2 : ℝ) * σ * ‖z - x0‖ ^ 2) ≤ (L / σ) * d z := by
    exact mul_le_mul_of_nonneg_left hprox hLσ_nonneg
  have hscaled' : (L / 2) * ‖z - x0‖ ^ 2 ≤ (L / σ) * d z := by
    have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ
    have hcalc :
        (L / σ) * ((1 / 2 : ℝ) * σ * ‖z - x0‖ ^ 2) = (L / 2) * ‖z - x0‖ ^ 2 := by
      field_simp [hσ_ne, mul_comm, mul_left_comm, mul_assoc]
    calc
      (L / 2) * ‖z - x0‖ ^ 2 =
          (L / σ) * ((1 / 2 : ℝ) * σ * ‖z - x0‖ ^ 2) := by
        symm
        exact hcalc
      _ ≤ (L / σ) * d z := hscaled
  have ht_nonneg : 0 ≤ (L / 2) * ‖z - x0‖ ^ 2 := by
    have hL2 : 0 ≤ L / 2 := by nlinarith [hL]
    exact mul_nonneg hL2 (pow_two_nonneg ‖z - x0‖)
  have hα_le1 : α 0 ≤ 1 := hα0.2
  calc
    (α 0) * ((L / 2) * ‖z - x0‖ ^ 2) ≤ 1 * ((L / 2) * ‖z - x0‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_right hα_le1 ht_nonneg
    _ = (L / 2) * ‖z - x0‖ ^ 2 := by ring
    _ ≤ (L / σ) * d z := hscaled'

/-- At a normalized center, the weighted objective after the quadratic step is at
most each feasible value of the initial proximal estimate objective. -/
private lemma initialEstimate_pointwise_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} (α : ℕ → ℝ)
    (hQ_closed : IsClosed Q) (hQ_convex : Convex ℝ Q)
    (hf_diff : ∀ x ∈ Q, DifferentiableAt ℝ f x) (hL : 0 < L)
    (hgrad_lipschitz :
      ∀ x ∈ Q, ∀ y ∈ Q,
        Module.Dual.unitSphereSup ((fderiv ℝ f x).toLinearMap - (fderiv ℝ f y).toLinearMap) ≤
          L * ‖x - y‖)
    (hconv : StrongConvexOn Q σ d) (hσ : 0 < σ) (x0 : Q)
    (hx0 : NesterovIsProxCenter Q d x0) (hα0 : α 0 ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ z ∈ Q,
      (α 0) * f (linearizedQuadraticStep Q f L x0) ≤
        (L / σ) * d z +
          (α 0) * (f x0 + ((fderiv ℝ f x0).toLinearMap) (z - x0)) := by
  intro z hz
  have hx0' : (x0 : E) ∈ Q := x0.property
  have hy0' : (linearizedQuadraticStep Q f L x0 : E) ∈ Q := (linearizedQuadraticStep Q f L x0).property
  have hupper :=
    fderiv_upper_bound_of_dual_lipschitz (hQ_convex := hQ_convex) (f := f) (hf_diff := hf_diff)
      (hL := hL) (hgrad_lipschitz := hgrad_lipschitz) x0 hx0' (linearizedQuadraticStep Q f L x0) hy0'
  let g : E → ℝ := fun y =>
    ((fderiv ℝ f x0).toLinearMap) (y - x0) + (L / 2) * ‖y - x0‖ ^ 2
  have hupper' : f (linearizedQuadraticStep Q f L x0) ≤ f x0 + g (linearizedQuadraticStep Q f L x0 : E) := by
    simpa [g, add_assoc] using hupper
  have hmodel_le : g (linearizedQuadraticStep Q f L x0 : E) ≤ g z := by
    exact (isMinOn_iff.mp (linearizedQuadraticStep_isMinOn hQ_closed (f := f) hL x0)) z hz
  have hupper_z : f (linearizedQuadraticStep Q f L x0) ≤ f x0 + g z := by
    have hmodel_le' : f x0 + g (linearizedQuadraticStep Q f L x0 : E) ≤ f x0 + g z := by
      simpa [add_comm] using (add_le_add_right hmodel_le (f x0))
    exact le_trans hupper' hmodel_le'
  have hα0_nonneg : 0 ≤ α 0 := by
    exact le_of_lt hα0.1
  have hmul :
      (α 0) * f (linearizedQuadraticStep Q f L x0) ≤ (α 0) * (f x0 + g z) := by
    exact mul_le_mul_of_nonneg_left hupper_z hα0_nonneg
  have hmul' :
      (α 0) * f (linearizedQuadraticStep Q f L x0) ≤
        (α 0) * f x0 + (α 0) * ((fderiv ℝ f x0).toLinearMap) (z - x0) +
          (α 0) * ((L / 2) * ‖z - x0‖ ^ 2) := by
    simpa [g, mul_add, add_assoc, add_left_comm, add_comm] using hmul
  have hscaled :
      (α 0) * ((L / 2) * ‖z - x0‖ ^ 2) ≤ (L / σ) * d z :=
    initialQuadratic_le_scaledProx (α := α) (hconv := hconv) (hx0 := hx0)
      (hσ := hσ) (hL := hL) (hα0 := hα0) z hz
  have hsum :
      (α 0) * f x0 + (α 0) * ((fderiv ℝ f x0).toLinearMap) (z - x0) +
          (α 0) * ((L / 2) * ‖z - x0‖ ^ 2)
        ≤
      (α 0) * f x0 + (α 0) * ((fderiv ℝ f x0).toLinearMap) (z - x0) +
          (L / σ) * d z := by
    have h :=
      add_le_add_left hscaled
        ((α 0) * f x0 + (α 0) * ((fderiv ℝ f x0).toLinearMap) (z - x0))
    simpa [add_assoc, add_left_comm, add_comm] using h
  have hfinal := le_trans hmul' hsum
  simpa [mul_add, add_assoc, add_left_comm, add_comm] using hfinal

/-- The index-zero proximal estimate bound holds for a closed convex feasible set when
the objective is differentiable at every feasible point and its derivative satisfies the
dual-norm Lipschitz bound with `L > 0`. The regularizer is strongly convex with `σ > 0`,
`xSeq 0` is its normalized center, `ySeq 0` is the quadratic step from that center,
and `α 0 ∈ (0, 1]`. -/
theorem proxEstimateBound_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} (α : ℕ → ℝ)
    (hQ_closed : IsClosed Q) (hQ_convex : Convex ℝ Q)
    (hf_diff : ∀ x ∈ Q, DifferentiableAt ℝ f x) (hL : 0 < L)
    (hgrad_lipschitz :
      ∀ x ∈ Q, ∀ y ∈ Q,
        Module.Dual.unitSphereSup ((fderiv ℝ f x).toLinearMap - (fderiv ℝ f y).toLinearMap) ≤
          L * ‖x - y‖)
    (hconv : StrongConvexOn Q σ d) (hσ : 0 < σ)
    (xSeq ySeq : ℕ → Q) (x0 : Q) (hx0 : NesterovIsProxCenter Q d x0)
    (hα0 : α 0 ∈ Set.Ioc (0 : ℝ) 1)
    (hxSeq0 : xSeq 0 = x0) (hySeq0 : ySeq 0 = linearizedQuadraticStep Q f L x0) :
    ProxEstimateBound Q f d L σ α xSeq ySeq 0 := by
  classical
  have hgoal :
      α 0 * f ↑(linearizedQuadraticStep Q f L x0) ≤
        sInf ((fun a ↦ L / σ * d a + α 0 * (f ↑x0 + fderiv ℝ f x0 (a - x0))) '' Q) := by
      refine le_csInf ?_ ?_
      · refine ⟨(L / σ) * d (x0 : E) +
          (α 0) * (f x0 + ((fderiv ℝ f x0).toLinearMap) ((x0 : E) - x0)), ?_⟩
        exact ⟨(x0 : E), x0.property, rfl⟩
      · intro b hb
        rcases hb with ⟨z, hz, rfl⟩
        exact
          initialEstimate_pointwise_lower_bound (α := α) (hQ_closed := hQ_closed)
            (hQ_convex := hQ_convex) (hf_diff := hf_diff) (hL := hL)
            (hgrad_lipschitz := hgrad_lipschitz) (hconv := hconv) (hσ := hσ) (x0 := x0)
            (hx0 := hx0) (hα0 := hα0) z hz
  have hobjective : proxEstimateObjective Q f d L σ α xSeq 0 =
      fun a ↦ L / σ * d a + α 0 * (f ↑x0 + fderiv ℝ f x0 (a - x0)) := by
    funext a
    unfold proxEstimateObjective
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, hxSeq0]
    rfl
  unfold ProxEstimateBound proxEstimateValue
  rw [hobjective, hySeq0]
  simpa only [accumulatedWeights, Nat.zero_add, Finset.range_one, Finset.sum_singleton] using hgoal

/-- Selects a feasible minimizer of the proximal estimate objective when one exists,
with `xSeq k` as the fallback when the infimum is unattained. -/
noncomputable def proxEstimateMinimizer {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (f d : E → ℝ) (L σ : ℝ) (α : ℕ → ℝ)
    (xSeq : ℕ → Q) (k : ℕ) : Q := by
  classical
  let g : E → ℝ := proxEstimateObjective Q f d L σ α xSeq k
  by_cases h : ∃ z : Q, IsMinOn g Q (z : E)
  · exact Classical.choose h
  · exact xSeq k

/-- When the proximal estimate objective has a feasible minimizer, its selected point
minimizes it on the feasible set. -/
private lemma proxEstimateMinimizer_isMinOn_of_exists {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} {α : ℕ → ℝ}
    {xSeq : ℕ → Q} {k : ℕ}
    (h :
      ∃ z : Q,
        IsMinOn (proxEstimateObjective Q f d L σ α xSeq k) Q (z : E)) :
    IsMinOn (proxEstimateObjective Q f d L σ α xSeq k) Q (proxEstimateMinimizer Q f d L σ α xSeq k : E) := by
  classical
  simpa only [proxEstimateMinimizer, dite_eq_left h] using (Classical.choose_spec h)

/-- On a closed feasible set in a finite-dimensional real normed space, a continuous
strongly convex regularizer with a normalized center makes the proximal estimate objective
attain its infimum when `L` and `σ` are positive. -/
private lemma exists_isMinOn_proxEstimateObjective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} {α : ℕ → ℝ}
    {xSeq : ℕ → Q} {k : ℕ} (hQ_closed : IsClosed Q) (hd_cont : ContinuousOn d Q)
    (hL : 0 < L) (hconv : StrongConvexOn Q σ d) (hσ : 0 < σ) (x0 : Q)
    (hx0 : NesterovIsProxCenter Q d x0) :
    ∃ z : Q,
      IsMinOn (proxEstimateObjective Q f d L σ α xSeq k) Q (z : E) := by
  classical
  let g : E → ℝ := proxEstimateObjective Q f d L σ α xSeq k
  let s : Module.Dual ℝ E :=
    Finset.sum (Finset.range (k + 1)) (fun i =>
      α i • (fderiv ℝ f (xSeq i)).toLinearMap)
  let c : ℝ :=
    Finset.sum (Finset.range (k + 1)) (fun i =>
      let xi : E := xSeq i
      α i * (f xi + ((fderiv ℝ f xi).toLinearMap) ((x0 : E) - xi)))
  let M : ℝ := Module.Dual.unitSphereSup (-s)
  let R : ℝ := max 0 (2 * M / L)
  let K : Set E := Metric.closedBall (x0 : E) R ∩ Q
  have hg_eq :
      g =
        fun z : E =>
          (L / σ) * d z + c + s (z - (x0 : E)) := by
    funext z
    have hs_apply :
        s (z - (x0 : E)) =
          Finset.sum (Finset.range (k + 1)) (fun i =>
            α i * ((fderiv ℝ f (xSeq i)).toLinearMap) (z - (x0 : E))) := by
      simp [s]
    calc
      g z =
          (L / σ) * d z +
            Finset.sum (Finset.range (k + 1)) (fun i =>
              let xi : E := xSeq i
              α i * (f xi + ((fderiv ℝ f xi).toLinearMap) (z - xi))) := rfl
      _ =
          (L / σ) * d z +
            Finset.sum (Finset.range (k + 1)) (fun i =>
              let xi : E := xSeq i
              α i * (f xi +
                (((fderiv ℝ f xi).toLinearMap) (z - (x0 : E)) +
                  ((fderiv ℝ f xi).toLinearMap) ((x0 : E) - xi)))) := by
            refine congrArg (fun t : ℝ => (L / σ) * d z + t) ?_
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hsplit :
                z - (xSeq i : E) =
                  (z - (x0 : E)) + ((x0 : E) - (xSeq i : E)) := by
              abel
            calc
              ((let xi : E := xSeq i;
                α i * (f xi + ((fderiv ℝ f xi).toLinearMap) (z - xi)))) =
                  α i *
                    (f (xSeq i) +
                      ((fderiv ℝ f (xSeq i)).toLinearMap) (z - (xSeq i : E))) := by
                  rfl
              _ =
                  α i *
                    (f (xSeq i) +
                      ((fderiv ℝ f (xSeq i)).toLinearMap)
                        ((z - (x0 : E)) + ((x0 : E) - (xSeq i : E)))) := by
                  rw [hsplit]
              _ =
                  α i *
                    (f (xSeq i) +
                      (((fderiv ℝ f (xSeq i)).toLinearMap) (z - (x0 : E)) +
                        ((fderiv ℝ f (xSeq i)).toLinearMap)
                          ((x0 : E) - (xSeq i : E)))) := by
                  simp
              _ =
                  ((let xi : E := xSeq i;
                    α i * (f xi +
                      (((fderiv ℝ f xi).toLinearMap) (z - (x0 : E)) +
                        ((fderiv ℝ f xi).toLinearMap) ((x0 : E) - xi))))) := by
                  rfl
      _ =
          (L / σ) * d z + c +
            Finset.sum (Finset.range (k + 1)) (fun i =>
              α i * ((fderiv ℝ f (xSeq i)).toLinearMap) (z - (x0 : E))) := by
            simp only [c, mul_add, Finset.sum_add_distrib]
            ring
      _ = (L / σ) * d z + c + s (z - (x0 : E)) := by
            rw [hs_apply]
  have hR_nonneg : 0 ≤ R := by
    exact le_max_left _ _
  have hx0K : (x0 : E) ∈ K := by
    refine ⟨?_, x0.property⟩
    simpa using (Metric.mem_closedBall_self (x := (x0 : E)) hR_nonneg)
  have hK_nonempty : K.Nonempty := ⟨x0, hx0K⟩
  have hK_compact : IsCompact K := by
    have hball : IsCompact (Metric.closedBall (x0 : E) R) :=
      isCompact_closedBall (x := (x0 : E)) (r := R)
    simpa [K, Set.inter_comm] using (hball.inter_right hQ_closed)
  have hd_cont_K : ContinuousOn d K := by
    exact hd_cont.mono (by intro z hz; exact hz.2)
  have hcont_s : Continuous fun z : E => s z := by
    simpa using (s.continuous_of_finiteDimensional)
  have hcont_lin : Continuous fun z : E => s (z - (x0 : E)) := by
    have hcont_sub : Continuous fun z : E => s z - s x0 := hcont_s.sub continuous_const
    simpa [map_sub] using hcont_sub
  have hcont_g' :
      ContinuousOn
        (fun z : E => (L / σ) * d z + c + s (z - (x0 : E))) K := by
    have hscaled : ContinuousOn (fun z : E => (L / σ) * d z) K :=
      continuousOn_const.mul hd_cont_K
    exact (hscaled.add continuousOn_const).add hcont_lin.continuousOn
  have hcont_g_on : ContinuousOn g K := by
    simpa [hg_eq] using hcont_g'
  obtain ⟨y, hyK, hyminK⟩ := hK_compact.exists_isMinOn hK_nonempty hcont_g_on
  have hyQ : y ∈ Q := hyK.2
  have hx0g : g (x0 : E) = c := by
    simp [hg_eq, hx0.value_eq_zero]
  have hyc : g y ≤ c := by
    have hxy : g y ≤ g x0 := (isMinOn_iff.mp hyminK) x0 hx0K
    simpa [hx0g] using hxy
  have houtside :
      ∀ z ∈ Q, R ≤ ‖z - (x0 : E)‖ → c ≤ g z := by
    intro z hzQ hzR
    have hR' : 2 * M / L ≤ ‖z - (x0 : E)‖ := by
      exact le_trans (le_max_right _ _) hzR
    have hR'' : 2 * M ≤ ‖z - (x0 : E)‖ * L := by
      have h := (div_le_iff₀ hL).1 hR'
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hlin : s (z - (x0 : E)) ≥ -M * ‖z - (x0 : E)‖ := by
      have h :=
        Module.Dual.apply_le_unitSphereSup_mul_norm (-s) (z - (x0 : E))
      have h' : -s (z - (x0 : E)) ≤ M * ‖z - (x0 : E)‖ := by
        simpa [M] using! h
      linarith
    have hprox : (1 / 2 : ℝ) * σ * ‖z - (x0 : E)‖ ^ 2 ≤ d z := by
      simpa [ge_iff_le] using
        (hx0.lower_bound hconv z hzQ)
    have hLσ_nonneg : 0 ≤ L / σ := by
      exact div_nonneg (le_of_lt hL) (le_of_lt hσ)
    have hscaled :
        (L / σ) * ((1 / 2 : ℝ) * σ * ‖z - (x0 : E)‖ ^ 2) ≤ (L / σ) * d z := by
      exact mul_le_mul_of_nonneg_left hprox hLσ_nonneg
    have hscaled' : (L / 2) * ‖z - (x0 : E)‖ ^ 2 ≤ (L / σ) * d z := by
      have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ
      have hcalc :
          (L / σ) * ((1 / 2 : ℝ) * σ * ‖z - (x0 : E)‖ ^ 2) =
            (L / 2) * ‖z - (x0 : E)‖ ^ 2 := by
        field_simp [hσ_ne, mul_comm, mul_left_comm, mul_assoc]
      calc
        (L / 2) * ‖z - (x0 : E)‖ ^ 2 =
            (L / σ) * ((1 / 2 : ℝ) * σ * ‖z - (x0 : E)‖ ^ 2) := by
          symm
          exact hcalc
        _ ≤ (L / σ) * d z := hscaled
    have hsum :
        -M * ‖z - (x0 : E)‖ + (L / 2) * ‖z - (x0 : E)‖ ^ 2 ≤
          s (z - (x0 : E)) + (L / σ) * d z := by
      linarith
    have hbound :
        c + (-M * ‖z - (x0 : E)‖ + (L / 2) * ‖z - (x0 : E)‖ ^ 2) ≤ g z := by
      have h := add_le_add_left hsum c
      simpa [hg_eq, add_assoc, add_left_comm, add_comm] using h
    have hquad : 0 ≤ -M * ‖z - (x0 : E)‖ + (L / 2) * ‖z - (x0 : E)‖ ^ 2 := by
      have hr : 0 ≤ ‖z - (x0 : E)‖ := norm_nonneg _
      nlinarith [hR'', hr, hL]
    have hbase : c ≤ c + (-M * ‖z - (x0 : E)‖ + (L / 2) * ‖z - (x0 : E)‖ ^ 2) := by
      linarith
    exact le_trans hbase hbound
  have hyminQ : IsMinOn g Q y := by
    intro z hzQ
    by_cases hzR : ‖z - (x0 : E)‖ ≤ R
    · have hzball : z ∈ Metric.closedBall (x0 : E) R := by
        exact (Metric.mem_closedBall).2 (by simpa [dist_eq_norm] using hzR)
      exact (isMinOn_iff.mp hyminK) z ⟨hzball, hzQ⟩
    · have hzR' : R ≤ ‖z - (x0 : E)‖ := le_of_not_ge hzR
      have hgz : c ≤ g z := houtside z hzQ hzR'
      exact le_trans hyc hgz
  refine ⟨⟨y, hyQ⟩, ?_⟩
  simpa [g] using hyminQ

/-- For a closed feasible set and a continuous strongly convex regularizer with a
normalized center, the selected point minimizes the proximal estimate objective when `L`
and `σ` are positive. -/
lemma proxEstimateMinimizer_isMinOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} {α : ℕ → ℝ}
    {xSeq : ℕ → Q} {k : ℕ} (hQ_closed : IsClosed Q) (hd_cont : ContinuousOn d Q)
    (hL : 0 < L) (hconv : StrongConvexOn Q σ d) (hσ : 0 < σ) (x0 : Q)
    (hx0 : NesterovIsProxCenter Q d x0) :
    IsMinOn (proxEstimateObjective Q f d L σ α xSeq k) Q (proxEstimateMinimizer Q f d L σ α xSeq k : E) := by
  exact proxEstimateMinimizer_isMinOn_of_exists
    (exists_isMinOn_proxEstimateObjective (Q := Q) (f := f) (d := d) (L := L) (σ := σ) (α := α)
      (xSeq := xSeq) (k := k) hQ_closed hd_cont hL hconv hσ x0 hx0)

/-- Interpolating a feasible point with the current iterate stays feasible. Its
displacement from the next iterate equals the weighted displacement from the estimate
minimizer when the next iterate uses the same coefficient. -/
lemma proxEstimate_segment_displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} (hQ_convex : Convex ℝ Q) {f d : E → ℝ} {L σ : ℝ}
    (α : ℕ → ℝ) (xSeq ySeq : ℕ → Q) (k : ℕ) {x : E} (hx : x ∈ Q)
    (hτ_nonneg : 0 ≤ α (k + 1) / accumulatedWeights α (k + 1))
    (hτ_le : α (k + 1) / accumulatedWeights α (k + 1) ≤ 1)
    (hx_update :
      (xSeq (k + 1) : E) =
        (α (k + 1) / accumulatedWeights α (k + 1)) • (proxEstimateMinimizer Q f d L σ α xSeq k : E) +
          (1 - α (k + 1) / accumulatedWeights α (k + 1)) • (ySeq k : E)) :
    let τ := α (k + 1) / accumulatedWeights α (k + 1)
    let y : E := τ • x + (1 - τ) • (ySeq k : E)
    y ∈ Q ∧ y - (xSeq (k + 1) : E) = τ • (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)) := by
  classical
  let τ := α (k + 1) / accumulatedWeights α (k + 1)
  let y : E := τ • x + (1 - τ) • (ySeq k : E)
  have hy_mem : y ∈ Q := by
    have hyk : (ySeq k : E) ∈ Q := (ySeq k).property
    have h1τ_nonneg : 0 ≤ 1 - τ := by linarith [hτ_le]
    have hsum : τ + (1 - τ) = 1 := by ring
    simpa [y] using hQ_convex hx hyk hτ_nonneg h1τ_nonneg hsum
  have hdiff :
      y - (xSeq (k + 1) : E) = τ • (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)) := by
    have hx_update' : (xSeq (k + 1) : E) =
        τ • (proxEstimateMinimizer Q f d L σ α xSeq k : E) + (1 - τ) • (ySeq k : E) := by
      simpa [τ] using hx_update
    calc
      y - (xSeq (k + 1) : E) =
          (τ • x + (1 - τ) • (ySeq k : E)) -
            (τ • (proxEstimateMinimizer Q f d L σ α xSeq k : E) + (1 - τ) • (ySeq k : E)) := by
        simp [y, hx_update']
      _ = τ • (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)) := by
        simp [sub_eq_add_neg, add_comm, add_assoc, smul_add]
  exact ⟨hy_mem, hdiff⟩

/-- When the next iterate is the prescribed affine interpolation, the sum of
the accumulated-weight pairing and the next-weight pairing reduces to the next weight
times the pairing of the displacement from the estimate minimizer. -/
lemma proxEstimate_weighted_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} (α : ℕ → ℝ)
    (xSeq ySeq : ℕ → Q) (k : ℕ) (hA_pos : 0 < accumulatedWeights α (k + 1))
    (hx_update :
      (xSeq (k + 1) : E) =
        (α (k + 1) / accumulatedWeights α (k + 1)) • (proxEstimateMinimizer Q f d L σ α xSeq k : E) +
          (1 - α (k + 1) / accumulatedWeights α (k + 1)) • (ySeq k : E))
    (g : Module.Dual ℝ E) (x : E) :
    accumulatedWeights α k * g ((ySeq k : E) - (xSeq (k + 1) : E)) +
        α (k + 1) * g (x - (xSeq (k + 1) : E)) =
      α (k + 1) * g (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)) := by
  have hsum : accumulatedWeights α (k + 1) = accumulatedWeights α k + α (k + 1) := by
    rw [accumulatedWeights_apply, accumulatedWeights_apply, Finset.sum_range_succ]
  have hab : accumulatedWeights α k + α (k + 1) ≠ 0 := by
    rw [← hsum]
    exact ne_of_gt hA_pos
  have hxLine : (xSeq (k + 1) : E) =
      AffineMap.lineMap (ySeq k : E) (proxEstimateMinimizer Q f d L σ α xSeq k : E)
        (α (k + 1) / (accumulatedWeights α k + α (k + 1))) := by
    simpa only [← hsum, AffineMap.lineMap_apply_module, add_comm] using hx_update
  rw [hxLine]
  exact g.weighted_sub_apply_lineMap (accumulatedWeights α k) (α (k + 1)) hab x
    (ySeq k : E) (proxEstimateMinimizer Q f d L σ α xSeq k : E)

/-- If `L ≥ 0`, `A > 0`, and `τ² ≤ 1 / A`, the coefficient `L / (2 * A)`
dominates the scaled coefficient `(L / 2) * τ²` in the squared-norm term. -/
lemma scaled_norm_sq_le_of_weight_sq_le_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L A τ : ℝ} (hL : 0 ≤ L) (hA : 0 < A) (hτ : τ ^ 2 ≤ 1 / A) (v : E) :
    (L / (2 * A)) * ‖v‖ ^ 2 ≥ (L / 2) * τ ^ 2 * ‖v‖ ^ 2 := by
  have hnonneg : 0 ≤ (L / 2) * ‖v‖ ^ 2 := by
    have hL2 : 0 ≤ L / 2 := by nlinarith
    exact mul_nonneg hL2 (pow_two_nonneg ‖v‖)
  have hτ_le :
      (L / 2) * τ ^ 2 * ‖v‖ ^ 2 ≤ (L / 2) * (1 / A) * ‖v‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hτ hnonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA
  calc
    (L / (2 * A)) * ‖v‖ ^ 2 = (L / 2) * (1 / A) * ‖v‖ ^ 2 := by
      field_simp [hA_ne, mul_comm, mul_left_comm, mul_assoc]
    _ ≥ (L / 2) * τ ^ 2 * ‖v‖ ^ 2 := by
      simpa [ge_iff_le] using hτ_le

/-- Under the displacement identity, the linear part of the quadratic model
scales by `τ` and the squared-norm part scales by `τ²`. -/
lemma proxEstimate_model_displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} (α : ℕ → ℝ)
    (xSeq : ℕ → Q) (k : ℕ) {x y : E} {τ : ℝ}
    (hy_shift :
      y - (xSeq (k + 1) : E) =
        τ • (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E))) (g : Module.Dual ℝ E) :
    (L / 2) * τ ^ 2 * ‖x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)‖ ^ 2 +
        τ * g (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)) =
      (L / 2) * ‖y - (xSeq (k + 1) : E)‖ ^ 2 + g (y - (xSeq (k + 1) : E)) := by
  have hnorm :
      ‖τ • (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E))‖ ^ 2 =
        τ ^ 2 * ‖x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)‖ ^ 2 := by
    calc
      ‖τ • (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E))‖ ^ 2 =
          (|τ| * ‖x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)‖) ^ 2 := by
        simp [norm_smul]
      _ = |τ| ^ 2 * ‖x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)‖ ^ 2 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (mul_pow |τ| ‖x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)‖ 2)
      _ = τ ^ 2 * ‖x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)‖ ^ 2 := by
        simp [pow_two]
  have hlin :
      g (τ • (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E))) =
        τ * g (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)) := by
    simp [map_smul]
  calc
    (L / 2) * τ ^ 2 * ‖x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)‖ ^ 2 +
        τ * g (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)) =
      (L / 2) * ‖τ • (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E))‖ ^ 2 +
        g (τ • (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E))) := by
      simp [hnorm, hlin, mul_comm, mul_left_comm, mul_assoc]
    _ = (L / 2) * ‖y - (xSeq (k + 1) : E)‖ ^ 2 + g (y - (xSeq (k + 1) : E)) := by
      simp [hy_shift]

/-- A positively weighted sum of the affine first-order models at feasible iterates
is convex on the common convex domain. -/
lemma proxEstimateModelSum_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} (hQ_convex : Convex ℝ Q) {f : E → ℝ} (α : ℕ → ℝ)
    (xSeq : ℕ → Q) (k : ℕ) (hα_pos : ∀ k, 0 < α k) :
    ConvexOn ℝ Q (fun x =>
      Finset.sum (Finset.range (k + 1)) (fun i =>
        α i * (f (xSeq i) +
          ((fderiv ℝ f (xSeq i)).toLinearMap) (x - xSeq i)))) := by
  classical
  let term : ℕ → E → ℝ := fun i x =>
    α i * (f (xSeq i) +
      ((fderiv ℝ f (xSeq i)).toLinearMap) (x - xSeq i))
  have hterm_convex : ∀ i, ConvexOn ℝ Q (term i) := by
    intro i
    let s : Module.Dual ℝ E := (fderiv ℝ f (xSeq i)).toLinearMap
    have hconst : ConvexOn ℝ Q (fun _ : E => f (xSeq i)) := convexOn_const _ hQ_convex
    have hlin : ConvexOn ℝ Q (fun x => s (x - (xSeq i : E))) :=
      s.convexOn_comp_sub_right hQ_convex (xSeq i)
    have hadd : ConvexOn ℝ Q (fun x => f (xSeq i) + s (x - (xSeq i : E))) := by
      simpa [add_comm, add_left_comm, add_assoc] using! hconst.add hlin
    have hα_nonneg : 0 ≤ α i := le_of_lt (hα_pos i)
    simpa only [term, Pi.smul_apply, smul_eq_mul, s] using hadd.smul hα_nonneg
  refine Finset.induction_on (Finset.range (k + 1)) ?_ ?_
  · simpa [term] using (convexOn_const (c := (0 : ℝ)) hQ_convex)
  · intro i s his hconv
    have hsum := hconv.add (hterm_convex i)
    simpa [term, Finset.sum_insert his, add_comm, add_left_comm, add_assoc] using! hsum

/-- For positive `L`, `σ` and weights, the estimate objective with a `σ`-strongly convex
regularizer grows from its attained infimum by at least `L / 2` times the squared
distance from the selected minimizer. -/
lemma proxEstimateValue_add_quadratic_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ}
    (α : ℕ → ℝ) (xSeq : ℕ → Q) (k : ℕ) (hQ_convex : Convex ℝ Q)
    (hconv : StrongConvexOn Q σ d) (hσ : 0 < σ) (hL : 0 < L) (hα_pos : ∀ k, 0 < α k)
    (hzk_min :
      IsMinOn
        (proxEstimateObjective Q f d L σ α xSeq k)
        Q (proxEstimateMinimizer Q f d L σ α xSeq k : E)) :
    ∀ x ∈ Q,
      proxEstimateValue Q f d L σ α xSeq k + (L / 2) * ‖x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)‖ ^ 2 ≤
        proxEstimateObjective Q f d L σ α xSeq k x := by
  have hscaled : StrongConvexOn Q L (fun x => (L / σ) * d x) := by
    refine ⟨hconv.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hconv_d := hconv.2 hx hy ha hb hab
    have hLσ_nonneg : 0 ≤ L / σ := by
      exact div_nonneg (le_of_lt hL) (le_of_lt hσ)
    have hscaled := mul_le_mul_of_nonneg_left hconv_d hLσ_nonneg
    have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ
    calc
      (L / σ) * d (a • x + b • y) ≤
          (L / σ) * (a * d x + b * d y - a * b * ((σ / 2) * ‖x - y‖ ^ (2 : ℕ))) := hscaled
      _ = a * ((L / σ) * d x) + b * ((L / σ) * d y) -
            a * b * ((L / 2) * ‖x - y‖ ^ (2 : ℕ)) := by
          field_simp [hσ_ne, mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg, add_comm,
            add_left_comm, add_assoc]
  have hsum_convex := proxEstimateModelSum_convexOn hQ_convex (f := f) α xSeq k hα_pos
  have hFk_strong : StrongConvexOn Q L (proxEstimateObjective Q f d L σ α xSeq k) := by
    have hsum := hscaled.add_convexOn hsum_convex
    rw [add_comm] at hsum
    exact hsum
  intro x hx
  have hzk_mem := (proxEstimateMinimizer Q f d L σ α xSeq k).property
  rw [proxEstimateValue, (hzk_min.isLeast_image hzk_mem).csInf_eq]
  exact hFk_strong.quadratic_growth_of_isMinOn_of_mem hzk_mem hzk_min x hx

/-- The proximal estimate bound propagates through one accelerated step. The objective is
convex and differentiable with `L`-Lipschitz derivative on the closed feasible set,
and the regularizer is `σ`-strongly convex. Positive weights satisfy the successor
square bound. The next iterate interpolates the selected estimate minimizer and current
quadratic step using the normalized coefficient, then takes a new quadratic step. -/
theorem proxEstimateBound_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} (α : ℕ → ℝ)
    (hQ_closed : IsClosed Q) (hQ_convex : Convex ℝ Q) (hf_convex : ConvexOn ℝ Q f)
    (hf_diff : ∀ x ∈ Q, DifferentiableAt ℝ f x) (hL : 0 < L)
    (hgrad_lipschitz :
      ∀ x ∈ Q, ∀ y ∈ Q,
        Module.Dual.unitSphereSup ((fderiv ℝ f x).toLinearMap - (fderiv ℝ f y).toLinearMap) ≤
          L * ‖x - y‖)
    (hconv : StrongConvexOn Q σ d) (hσ : 0 < σ)
    (xSeq ySeq : ℕ → Q) (k : ℕ) (hα_pos : ∀ k, 0 < α k)
    (hα_sq : ∀ k, (α (k + 1)) ^ 2 ≤ accumulatedWeights α (k + 1))
    (hRk : ProxEstimateBound Q f d L σ α xSeq ySeq k)
    (hzk_min :
      IsMinOn
        (proxEstimateObjective Q f d L σ α xSeq k)
        Q (proxEstimateMinimizer Q f d L σ α xSeq k : E))
    (hx_update :
      (xSeq (k + 1) : E) =
        weightCoefficient α k • (proxEstimateMinimizer Q f d L σ α xSeq k : E) +
          (1 - weightCoefficient α k) • (ySeq k : E))
    (hy_update : ySeq (k + 1) = linearizedQuadraticStep Q f L (xSeq (k + 1))) :
    ProxEstimateBound Q f d L σ α xSeq ySeq (k + 1) := by
  classical
  let A := accumulatedWeights α (k + 1)
  let τ := weightCoefficient α k
  have hτ_props : 0 < A ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ τ ^ 2 ≤ 1 / A := by
    exact weightCoefficient_bounds α k hα_pos hα_sq
  rcases hτ_props with ⟨hA_pos, hτ_nonneg, hτ_le, hτ_sq⟩
  have hA_nonneg : 0 ≤ A := le_of_lt hA_pos
  have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA_pos
  let xk1 : E := xSeq (k + 1)
  let zk : E := proxEstimateMinimizer Q f d L σ α xSeq k
  let g : Module.Dual ℝ E := (fderiv ℝ f (xSeq (k + 1))).toLinearMap
  let model : E → ℝ := fun y => g (y - xk1) + (L / 2) * ‖y - xk1‖ ^ 2
  have hpoint :
      ∀ z ∈ Q,
        A * f (ySeq (k + 1)) ≤
          proxEstimateObjective Q f d L σ α xSeq (k + 1) z := by
    intro z hz
    have hmodel_ge :
        model (ySeq (k + 1) : E) ≥ f (ySeq (k + 1)) - f xk1 := by
      have h :=
        sub_le_linearizedQuadraticStep_model (hQ_convex := hQ_convex) (hf_diff := hf_diff)
          (hL := hL) (hgrad_lipschitz := hgrad_lipschitz) (x0 := xSeq (k + 1))
      have h' : model (linearizedQuadraticStep Q f L (xSeq (k + 1)) : E) ≥
          f (linearizedQuadraticStep Q f L (xSeq (k + 1))) - f xk1 := by
        simpa [model, g, xk1] using h
      simpa [hy_update] using h'
    have hfy_le : f (ySeq (k + 1)) ≤ f xk1 + model (ySeq (k + 1) : E) := by
      linarith [hmodel_ge]
    have hfy_mul :
        A * f (ySeq (k + 1)) ≤ A * (f xk1 + model (ySeq (k + 1) : E)) := by
      exact mul_le_mul_of_nonneg_left hfy_le hA_nonneg
    let y : E := τ • z + (1 - τ) • (ySeq k : E)
    have hy_data :
        y ∈ Q ∧ y - xk1 = τ • (z - zk) := by
      have h :=
        proxEstimate_segment_displacement (hQ_convex := hQ_convex) (α := α) (xSeq := xSeq)
          (ySeq := ySeq) (k := k) (x := z) (hx := hz) (hτ_nonneg := hτ_nonneg)
          (hτ_le := hτ_le) (hx_update := hx_update)
      simpa [y, τ, weightCoefficient_apply, xk1, zk] using h
    have hy_mem : y ∈ Q := hy_data.1
    have hy_shift : y - xk1 = τ • (z - zk) := hy_data.2
    have hmodel_le : model (ySeq (k + 1) : E) ≤ model y := by
      have h :=
        (isMinOn_iff.mp (linearizedQuadraticStep_isMinOn hQ_closed (f := f) hL (xSeq (k + 1)))) y hy_mem
      have h' : model (linearizedQuadraticStep Q f L (xSeq (k + 1)) : E) ≤ model y := by
        simpa [model, g, xk1] using h
      simpa [hy_update] using h'
    have hmodel_le_mul :
        A * (f xk1 + model (ySeq (k + 1) : E)) ≤ A * (f xk1 + model y) := by
      have hadd : f xk1 + model (ySeq (k + 1) : E) ≤ f xk1 + model y := by
        have h := add_le_add_left hmodel_le (f xk1)
        simpa [add_comm, add_left_comm, add_assoc] using h
      exact mul_le_mul_of_nonneg_left hadd hA_nonneg
    have hmodel_eq :
        model y =
          (L / 2) * τ ^ 2 * ‖z - zk‖ ^ 2 + τ * g (z - zk) := by
      have h :=
        proxEstimate_model_displacement (α := α) (xSeq := xSeq) (k := k)
          (x := z) (y := y) (τ := τ) (hy_shift := hy_shift) g
      calc
        model y = g (y - xk1) + (L / 2) * ‖y - xk1‖ ^ 2 := rfl
        _ = (L / 2) * ‖y - xk1‖ ^ 2 + g (y - xk1) := by
          ac_rfl
        _ = (L / 2) * τ ^ 2 * ‖z - zk‖ ^ 2 + τ * g (z - zk) := by
          simpa [xk1, zk, y] using h.symm
    have hcoeff :
        A * ((L / 2) * τ ^ 2 * ‖z - zk‖ ^ 2 + τ * g (z - zk)) ≤
          (L / 2) * ‖z - zk‖ ^ 2 + α (k + 1) * g (z - zk) := by
      have hcoeff_base :
          (L / 2) * τ ^ 2 * ‖z - zk‖ ^ 2 ≤ (L / (2 * A)) * ‖z - zk‖ ^ 2 := by
        have h :=
          scaled_norm_sq_le_of_weight_sq_le_inv (L := L) (A := A) (τ := τ) (hL := le_of_lt hL)
            (hA := hA_pos) (hτ := hτ_sq) (v := (z - zk))
        simpa [ge_iff_le] using h
      have hcoeff_add :
          (L / 2) * τ ^ 2 * ‖z - zk‖ ^ 2 + τ * g (z - zk) ≤
            (L / (2 * A)) * ‖z - zk‖ ^ 2 + τ * g (z - zk) := by
        have h := add_le_add_right hcoeff_base (τ * g (z - zk))
        simpa [add_comm, add_left_comm, add_assoc] using h
      have hcoeff_mul :
          A * ((L / 2) * τ ^ 2 * ‖z - zk‖ ^ 2 + τ * g (z - zk)) ≤
            A * ((L / (2 * A)) * ‖z - zk‖ ^ 2 + τ * g (z - zk)) := by
        exact mul_le_mul_of_nonneg_left hcoeff_add hA_nonneg
      have hAtau : A * τ = α (k + 1) := by
        calc
          A * τ = A * (α (k + 1) / A) := by simp [τ, weightCoefficient_apply, A]
          _ = α (k + 1) := by
            field_simp [hA_ne]
      have hcoeff_simp :
          A * ((L / (2 * A)) * ‖z - zk‖ ^ 2 + τ * g (z - zk)) =
            (L / 2) * ‖z - zk‖ ^ 2 + α (k + 1) * g (z - zk) := by
        calc
          A * ((L / (2 * A)) * ‖z - zk‖ ^ 2 + τ * g (z - zk)) =
              A * ((L / (2 * A)) * ‖z - zk‖ ^ 2) + A * (τ * g (z - zk)) := by
                simp only [mul_add]
          _ = (L / 2) * ‖z - zk‖ ^ 2 + (A * τ) * g (z - zk) := by
                field_simp [hA_ne, mul_comm, mul_left_comm, mul_assoc]
          _ = (L / 2) * ‖z - zk‖ ^ 2 + α (k + 1) * g (z - zk) := by
                rw [hAtau]
      exact hcoeff_mul.trans hcoeff_simp.le
    have hmodel_bound :
        A * f (ySeq (k + 1)) ≤
          A * f xk1 + (L / 2) * ‖z - zk‖ ^ 2 + α (k + 1) * g (z - zk) := by
      calc
        A * f (ySeq (k + 1)) ≤ A * (f xk1 + model (ySeq (k + 1) : E)) := hfy_mul
        _ ≤ A * (f xk1 + model y) := hmodel_le_mul
        _ = A * (f xk1 + ((L / 2) * τ ^ 2 * ‖z - zk‖ ^ 2 +
            τ * g (z - zk))) := by
          simp [hmodel_eq]
        _ = A * f xk1 + A * ((L / 2) * τ ^ 2 * ‖z - zk‖ ^ 2 +
            τ * g (z - zk)) := by
          simp only [mul_add]
        _ ≤ A * f xk1 + (L / 2) * ‖z - zk‖ ^ 2 + α (k + 1) * g (z - zk) := by
          have h := add_le_add_left hcoeff (A * f xk1)
          simpa [add_comm, add_left_comm, add_assoc] using h
    have hA_old_nonneg : 0 ≤ accumulatedWeights α k := by
      unfold accumulatedWeights
      exact Finset.sum_nonneg (fun i _ => le_of_lt (hα_pos i))
    have hsupport :
        f (ySeq k) ≥ f xk1 + g ((ySeq k : E) - xk1) := by
      have hxk1' : (xSeq (k + 1) : E) ∈ Q := (xSeq (k + 1)).property
      have hyk' : (ySeq k : E) ∈ Q := (ySeq k).property
      exact
        hf_convex.firstOrder_of_hasFDerivAt (hf_diff (xSeq (k + 1)) hxk1').hasFDerivAt hxk1' hyk'
    have hsupport_scaled :
        accumulatedWeights α k * (f xk1 + g ((ySeq k : E) - xk1)) ≤
          accumulatedWeights α k * f (ySeq k) := by
      exact mul_le_mul_of_nonneg_left hsupport hA_old_nonneg
    have hpsi_linear :
        accumulatedWeights α k * (f xk1 + g ((ySeq k : E) - xk1)) ≤
          proxEstimateValue Q f d L σ α xSeq k := by
      exact le_trans hsupport_scaled hRk
    have hpsi_plus :
        accumulatedWeights α k * (f xk1 + g ((ySeq k : E) - xk1)) +
            α (k + 1) * (f xk1 + g (z - xk1)) ≤
          proxEstimateValue Q f d L σ α xSeq k + α (k + 1) * (f xk1 + g (z - xk1)) := by
      have h := add_le_add_right hpsi_linear (α (k + 1) * (f xk1 + g (z - xk1)))
      simpa [add_comm, add_left_comm, add_assoc] using h
    have hcombine :
        accumulatedWeights α k * g ((ySeq k : E) - xk1) +
            α (k + 1) * g (z - xk1) =
          α (k + 1) * g (z - zk) := by
      have h :=
        proxEstimate_weighted_pairing (α := α) (xSeq := xSeq) (ySeq := ySeq)
          (k := k) (hA_pos := hA_pos) (hx_update := hx_update) g z
      simpa [xk1, zk] using h
    have hA_sum : A = accumulatedWeights α k + α (k + 1) := by
      simp [A, accumulatedWeights, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
    have hpsi_plus' :
        A * f xk1 + α (k + 1) * g (z - zk) ≤
          proxEstimateValue Q f d L σ α xSeq k + α (k + 1) * (f xk1 + g (z - xk1)) := by
      calc
        A * f xk1 + α (k + 1) * g (z - zk) =
            accumulatedWeights α k * (f xk1 + g ((ySeq k : E) - xk1)) +
              α (k + 1) * (f xk1 + g (z - xk1)) := by
          calc
            A * f xk1 + α (k + 1) * g (z - zk) =
                (accumulatedWeights α k + α (k + 1)) * f xk1 + α (k + 1) * g (z - zk) := by
              simp [hA_sum]
            _ =
                accumulatedWeights α k * f xk1 + α (k + 1) * f xk1 +
                  α (k + 1) * g (z - zk) := by
              ring
            _ =
                accumulatedWeights α k * f xk1 + α (k + 1) * f xk1 +
                  (accumulatedWeights α k * g ((ySeq k : E) - xk1) +
                    α (k + 1) * g (z - xk1)) := by
              rw [hcombine]
            _ =
                accumulatedWeights α k * (f xk1 + g ((ySeq k : E) - xk1)) +
                  α (k + 1) * (f xk1 + g (z - xk1)) := by
              ring
        _ ≤ proxEstimateValue Q f d L σ α xSeq k + α (k + 1) * (f xk1 + g (z - xk1)) := by
          exact hpsi_plus
    have hpsi_plus'' :
        A * f xk1 + (L / 2) * ‖z - zk‖ ^ 2 + α (k + 1) * g (z - zk) ≤
          proxEstimateValue Q f d L σ α xSeq k + (L / 2) * ‖z - zk‖ ^ 2 +
            α (k + 1) * (f xk1 + g (z - xk1)) := by
      have h := add_le_add_right hpsi_plus' ((L / 2) * ‖z - zk‖ ^ 2)
      simpa [add_comm, add_left_comm, add_assoc] using h
    have hFk_lower :=
      proxEstimateValue_add_quadratic_le (α := α) (xSeq := xSeq) (k := k)
        (hQ_convex := hQ_convex) (hconv := hconv) (hσ := hσ) (hL := hL) (hα_pos := hα_pos)
        (hzk_min := hzk_min) z hz
    have hFk1_lower :
        proxEstimateValue Q f d L σ α xSeq k + (L / 2) * ‖z - zk‖ ^ 2 +
            α (k + 1) * (f xk1 + g (z - xk1)) ≤
          proxEstimateObjective Q f d L σ α xSeq (k + 1) z := by
      let term : ℕ → ℝ := fun i =>
        α i * (f (xSeq i) +
          ((fderiv ℝ f (xSeq i)).toLinearMap) (z - xSeq i))
      have h' :
          proxEstimateValue Q f d L σ α xSeq k + (L / 2) * ‖z - zk‖ ^ 2 +
              α (k + 1) * (f xk1 + g (z - xk1)) ≤
            (L / σ) * d z + Finset.sum (Finset.range (k + 1)) term +
              α (k + 1) * (f xk1 + g (z - xk1)) := by
        have h :=
          add_le_add_right hFk_lower (α (k + 1) * (f xk1 + g (z - xk1)))
        simpa [proxEstimateObjective, term] using h
      have h'' :
          proxEstimateValue Q f d L σ α xSeq k + (L / 2) * ‖z - zk‖ ^ 2 +
              α (k + 1) * (f xk1 + g (z - xk1)) ≤
            (L / σ) * d z + Finset.sum (Finset.range (k + 1)) term + term (k + 1) := by
        simpa [term, xk1, g, add_assoc] using h'
      simpa [proxEstimateObjective, term, Finset.sum_range_succ, add_assoc] using h''
    exact le_trans (le_trans hmodel_bound hpsi_plus'') hFk1_lower
  unfold ProxEstimateBound proxEstimateValue
  refine le_csInf ⟨_, ⟨(xSeq (k + 1) : E), (xSeq (k + 1)).property, rfl⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hpoint z hz

/-- When the selected point minimizes the proximal estimate objective on the feasible
set, its infimum is at most the objective evaluated at any feasible point. -/
lemma proxEstimateValue_le_objective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} (α : ℕ → ℝ)
    (xSeq : ℕ → Q) (k : ℕ)
    (hzk_min :
      IsMinOn
        (proxEstimateObjective Q f d L σ α xSeq k)
        Q (proxEstimateMinimizer Q f d L σ α xSeq k : E)) :
    ∀ x ∈ Q,
      proxEstimateValue Q f d L σ α xSeq k ≤
        proxEstimateObjective Q f d L σ α xSeq k x := by
  intro x hx
  have hleast := hzk_min.isLeast_image (proxEstimateMinimizer Q f d L σ α xSeq k).property
  rw [proxEstimateValue, hleast.csInf_eq]
  exact hleast.2 ⟨x, hx, rfl⟩

/-- For a convex objective differentiable at each feasible point and positive weights,
the attained proximal estimate infimum is bounded above at every feasible comparison
point by the scaled prox term plus the accumulated weight times the objective value. -/
lemma proxEstimateValue_le_scaled_prox_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} (α : ℕ → ℝ)
    (xSeq : ℕ → Q) (k : ℕ) (hQ_convex : Convex ℝ Q) (hf_convex : ConvexOn ℝ Q f)
    (hf_diff : ∀ x ∈ Q, DifferentiableAt ℝ f x) (hα_pos : ∀ k, 0 < α k)
    (hzk_min :
      IsMinOn
        (proxEstimateObjective Q f d L σ α xSeq k)
        Q (proxEstimateMinimizer Q f d L σ α xSeq k : E)) :
    ∀ xstar ∈ Q,
      proxEstimateValue Q f d L σ α xSeq k ≤ (L / σ) * d xstar + accumulatedWeights α k * f xstar := by
  classical
  intro xstar hxstar
  have hpsi_le :=
    proxEstimateValue_le_objective (α := α) (xSeq := xSeq) (k := k) (hzk_min := hzk_min)
      xstar hxstar
  have hsum_le :
      Finset.sum (Finset.range (k + 1)) (fun i =>
        α i * (f (xSeq i) +
          ((fderiv ℝ f (xSeq i)).toLinearMap) (xstar - xSeq i))) ≤
        Finset.sum (Finset.range (k + 1)) (fun i => α i * f xstar) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hx_i : (xSeq i : E) ∈ Q := (xSeq i).property
    have hsupport :
        f xstar ≥ f (xSeq i) +
          ((fderiv ℝ f (xSeq i)).toLinearMap) (xstar - xSeq i) := by
      exact
        hf_convex.firstOrder_of_hasFDerivAt (hf_diff (xSeq i) hx_i).hasFDerivAt hx_i hxstar
    have hα_nonneg : 0 ≤ α i := le_of_lt (hα_pos i)
    exact mul_le_mul_of_nonneg_left hsupport hα_nonneg
  have hsum_eq :
      Finset.sum (Finset.range (k + 1)) (fun i => α i * f xstar) =
        accumulatedWeights α k * f xstar := by
    have hsum :=
      (Finset.sum_mul (s := Finset.range (k + 1)) (f := α) (a := f xstar))
    simpa [accumulatedWeights, mul_comm, mul_left_comm, mul_assoc] using hsum.symm
  have hpsi_le' :
      proxEstimateValue Q f d L σ α xSeq k ≤
        (L / σ) * d xstar +
          Finset.sum (Finset.range (k + 1)) (fun i => α i * f xstar) := by
    exact hpsi_le.trans (add_le_add (le_refl ((L / σ) * d xstar)) hsum_le)
  calc
    proxEstimateValue Q f d L σ α xSeq k ≤
        (L / σ) * d xstar +
          Finset.sum (Finset.range (k + 1)) (fun i => α i * f xstar) := hpsi_le'
    _ = (L / σ) * d xstar + accumulatedWeights α k * f xstar := by
        simp [hsum_eq]

/-- With positive accumulated weight, a proximal estimate bound and an upper bound on the
estimate value give an objective gap bounded by the scaled prox term divided by the
accumulated weight. -/
lemma ProxEstimateBound.gap_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ}
    (α : ℕ → ℝ) (xSeq ySeq : ℕ → Q) (xstar : E) (k : ℕ)
    (hA_pos : 0 < accumulatedWeights α k)
    (hRk : ProxEstimateBound Q f d L σ α xSeq ySeq k)
    (hpsi :
      proxEstimateValue Q f d L σ α xSeq k ≤ (L / σ) * d xstar + accumulatedWeights α k * f xstar) :
    f (ySeq k) - f xstar ≤ (L / σ) * d xstar / accumulatedWeights α k := by
  have hcombine :
      accumulatedWeights α k * f (ySeq k) ≤ (L / σ) * d xstar + accumulatedWeights α k * f xstar := by
    exact le_trans hRk hpsi
  have hgap :
      accumulatedWeights α k * (f (ySeq k) - f xstar) ≤ (L / σ) * d xstar := by
    linarith
  have hgap' :
      (f (ySeq k) - f xstar) * accumulatedWeights α k ≤ (L / σ) * d xstar := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hgap
  have hA_ne : accumulatedWeights α k ≠ 0 := ne_of_gt hA_pos
  have hAinv_pos : 0 < (accumulatedWeights α k)⁻¹ := inv_pos.mpr hA_pos
  have hgap'' :=
    mul_le_mul_of_nonneg_right hgap' (le_of_lt hAinv_pos)
  have hgap''' :
      f (ySeq k) - f xstar ≤ (L / σ) * d xstar / accumulatedWeights α k := by
    simpa [div_eq_mul_inv, mul_assoc, hA_ne] using hgap''
  exact hgap'''

end ReasLib.Optimization
