/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.WithTopFunction
public import ReasLib.Optimization.Proximal.WithTop
public import ReasLib.Optimization.Proximal.WithTop.Optimality
public import ReasLib.Optimization.Proximal.WithTopIndicator
import Mathlib.Tactic.Abel
import Mathlib.Topology.Semicontinuity.Basic
import ReasLib.Analysis.InnerProductSpace.Quadratic

/-!
# Proximal-gradient descent for WithTop penalties

A proximal minimizer for a `WithTop ℝ` penalty bounds the linear-quadratic model
at the new point by its value at the current point. With inverse stepsize `t` and
gradient Lipschitz constant `L`, this bounds the composite objective decrease
below by `(t - L) / 2` times the squared step norm. For a convex penalty, the
coefficient improves to `t - L / 2`.

For the indicator of a nonempty closed nonconvex set, the proximal update is a
metric projection of the gradient step. The decrease estimate then applies to
the smooth objective on the feasible set.
-/

public section

namespace Moreau

/-- For nonzero `t`, the quadratic penalty centered at `u - t⁻¹ • g` equals the
quadratic penalty centered at `u` plus a linear pairing and a constant. -/
private lemma shifted_quadratic_penalty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : t ≠ 0) (u v g : E) :
    (t / 2) * ‖v - (u - t⁻¹ • g)‖ ^ 2 =
      inner ℝ (v - u) g + (t / 2) * ‖v - u‖ ^ 2 + (t / 2) * ‖t⁻¹ • g‖ ^ 2 := by
  rw [forward_shift_norm_sq_expansion u v g t⁻¹, ← real_inner_comm g (v - u)]
  -- The cross-term coefficient is `t * t⁻¹`, so it reduces to one.
  calc
    _ = (t * t⁻¹) * inner ℝ (v - u) g +
          (t / 2) * ‖v - u‖ ^ 2 + (t / 2) * ‖t⁻¹ • g‖ ^ 2 := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht, one_mul]

/-- For nonzero `t`, any proximal minimizer at `u - t⁻¹ • g` has `WithTop ℝ`
linear-quadratic model value at most `σ u`. -/
theorem linear_quadratic_model_le_of_mem_prox {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : E → WithTop ℝ} {t : ℝ} (ht : t ≠ 0)
    {u uNext g : E} (huNext : uNext ∈ Moreau.prox σ t (u - t⁻¹ • g)) :
    ((inner ℝ (uNext - u) g + (t / 2) * ‖uNext - u‖ ^ 2 : ℝ) : WithTop ℝ) + σ uNext ≤
      σ u := by
  -- Compare the proximal minimizer with the base point, where the displacement vanishes.
  have hCompare := (isMinOn_univ_iff.mp (mem_prox_iff.mp huNext)) u
  rw [objective_apply, objective_apply, shifted_quadratic_penalty ht u uNext g,
    sub_sub_cancel] at hCompare
  -- Move the common finite penalty to the right of each sum before canceling it.
  rw [WithTop.coe_add, ← add_assoc, add_comm (σ uNext)] at hCompare
  exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp hCompare

/-- A real upper bound `a ≤ b + k` and a bound `↑k + sNext ≤ s` imply
`↑a + sNext ≤ ↑b + s` in `WithTop ℝ`. -/
private lemma add_real_le_of_model_le {a b k : ℝ} {s sNext : WithTop ℝ}
    (ha : a ≤ b + k) (hs : (k : WithTop ℝ) + sNext ≤ s) :
    (a : WithTop ℝ) + sNext ≤ (b : WithTop ℝ) + s := by
  -- Lift the real inequality and group the terms bounded by the model comparison.
  calc
    (a : WithTop ℝ) + sNext ≤ ((b + k : ℝ) : WithTop ℝ) + sNext :=
      add_le_add_left (WithTop.coe_le_coe.mpr ha) sNext
    _ = (b : WithTop ℝ) + ((k : WithTop ℝ) + sNext) := by
      rw [WithTop.coe_add, add_assoc]
    _ ≤ (b : WithTop ℝ) + s := add_le_add_right hs _

/-- For a `C¹` function `h` with `Lh`-Lipschitz gradient and a proper, lower
semicontinuous, bounded-below penalty `σ` on Euclidean space, every proximal-gradient
update from the effective domain with `t > Lh` decreases `h + σ` by at least
`(t - Lh) / 2` times the squared step norm, without a convexity assumption. -/
theorem proximal_gradient_sufficient_decrease {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ} {Lh : NNReal}
    (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith Lh (gradient h))
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hBounded : BddBelow (Set.range σ)) {t : ℝ} (ht : (Lh : ℝ) < t)
    {u uNext : EuclideanSpace ℝ (Fin d)} (hu : u ∈ withTopEffectiveDomain σ)
    (huNext : uNext ∈ Moreau.prox σ t (u - t⁻¹ • gradient h u)) :
    WithTop.some (h uNext) + σ uNext ≤
      WithTop.some (h u - ((t - (Lh : ℝ)) / 2) * ‖uNext - u‖ ^ 2) + σ u := by
  -- The proximal comparison bounds the linear-quadratic model at the new point.
  have ht₀ : t ≠ 0 := (lt_of_le_of_lt Lh.coe_nonneg ht).ne'
  have hModel := linear_quadratic_model_le_of_mem_prox ht₀ huNext
  let linear := inner ℝ (uNext - u) (gradient h u)
  let sqStep := ‖uNext - u‖ ^ 2
  -- The smooth upper bound has the same linear term and a smaller quadratic coefficient.
  have hDescent : h uNext ≤ h u + linear + ((Lh : ℝ) / 2) * sqStep :=
    ContDiff.descentLemma hSmooth hLip uNext u
  have hRearrange : h u + linear + ((Lh : ℝ) / 2) * sqStep =
      (h u - ((t - (Lh : ℝ)) / 2) * sqStep) + (linear + (t / 2) * sqStep) := by
    ring
  -- Grouping the shared model terms leaves exactly the stated decrease.
  rw [hRearrange] at hDescent
  exact add_real_le_of_model_le hDescent hModel

end Moreau

open scoped NNReal

/-- An upper bound on the penalty's linear-quadratic model gives
descent with the model coefficient minus half the gradient Lipschitz constant. -/
private lemma Moreau.descent_of_prox_model {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ} {Lh : ℝ≥0}
    (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith Lh (gradient h))
    {u v : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hModel : WithTop.some (inner ℝ (v - u) (gradient h u) + c * ‖v - u‖ ^ 2) + σ v ≤ σ u) :
    WithTop.some (h v) + σ v ≤
      WithTop.some (h u - (c - (Lh : ℝ) / 2) * ‖v - u‖ ^ 2) + σ u := by
  let model := inner ℝ (v - u) (gradient h u) + c * ‖v - u‖ ^ 2
  let base := h u - (c - (Lh : ℝ) / 2) * ‖v - u‖ ^ 2
  -- Match the smooth upper model with the assumed penalty comparison.
  have hRearrange : h u + inner ℝ (v - u) (gradient h u) + (Lh / 2 : ℝ) * ‖v - u‖ ^ 2 =
      base + model := by
    dsimp [base, model]
    ring
  have hDescent := ContDiff.descentLemma hSmooth hLip v u
  rw [hRearrange] at hDescent
  exact Moreau.add_real_le_of_model_le hDescent hModel

/-- For a C¹ function `h` with `L`-Lipschitz gradient, a proximal-gradient step
with nonzero quadratic coefficient `a` satisfies the additive composite objective
bound with coefficient `(a - L) / 2`. The starting objective may be `⊤`. -/
theorem Moreau.prox_gradient_additive_decrease {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    {L : ℝ≥0} (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith L (gradient h))
    {a : ℝ} (ha : a ≠ 0) {u v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Moreau.prox σ a (u - a⁻¹ • gradient h u)) :
    ((((a - (L : ℝ)) / 2) * ‖v - u‖ ^ 2 : ℝ) : WithTop ℝ) + (σ v + (h v : WithTop ℝ)) ≤
      σ u + (h u : WithTop ℝ) := by
  let δ := ((a - (L : ℝ)) / 2) * ‖v - u‖ ^ 2
  have hModel := Moreau.linear_quadratic_model_le_of_mem_prox ha hv
  have hDrop : (h v : WithTop ℝ) + σ v ≤ ((h u - δ : ℝ) : WithTop ℝ) + σ u := by
    simpa only [δ, sub_div] using Moreau.descent_of_prox_model hSmooth hLip hModel
  -- Translation by a finite real value gives an inequality in `WithTop ℝ`.
  have hTranslate : (δ : WithTop ℝ) + (((h u - δ : ℝ) : WithTop ℝ) + σ u) =
      (h u : WithTop ℝ) + σ u := by
    rw [← add_assoc, ← WithTop.coe_add, ← add_sub_assoc, add_sub_cancel_left]
  rw [add_comm (σ v), add_comm (σ u)]
  exact (add_le_add_right hDrop (δ : WithTop ℝ)).trans_eq hTranslate

/-- A proximal-gradient step with `0 < t` satisfies the composite objective bound.
Its quadratic decrease coefficient is positive when `(Lh : ℝ) < t`. -/
theorem Moreau.prox_gradient_decrease {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ} {Lh : ℝ≥0}
    (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith Lh (gradient h))
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hBounded : BddBelow (Set.range σ)) {t : ℝ} (ht : 0 < t)
    {u uNext : EuclideanSpace ℝ (Fin d)} (hu : u ∈ withTopEffectiveDomain σ)
    (huNext : uNext ∈ Moreau.prox σ t (u - t⁻¹ • gradient h u)) :
    WithTop.some (h uNext) + σ uNext ≤
      WithTop.some (h u - ((t - (Lh : ℝ)) / 2) * ‖uNext - u‖ ^ 2) + σ u := by
  have hModel := Moreau.linear_quadratic_model_le_of_mem_prox ht.ne' huNext
  -- The model comparison and smooth descent differ by the advertised coefficient.
  rw [sub_div]
  exact Moreau.descent_of_prox_model hSmooth hLip hModel

/-- The proximal-gradient update with an indicator penalty is a metric projection
of the gradient step onto the nonempty closed nonconvex feasible set. -/
theorem Moreau.mem_prox_gradient_indicatorTop_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hNonempty : X.Nonempty) (hClosed : IsClosed X)
    (hNonconvex : ¬ Convex ℝ X) (hSmooth : ContDiff ℝ 1 h) {t : ℝ} (ht : 0 < t)
    {u uNext : EuclideanSpace ℝ (Fin d)} :
    uNext ∈ Moreau.prox X.indicatorTop t (u - t⁻¹ • gradient h u) ↔
      uNext ∈ X.metricProjection (u - t⁻¹ • gradient h u) := by
  -- With an indicator penalty the two update sets agree at every center.
  rw [Moreau.prox_indicatorTop_eq_metricProjection X _ t hNonempty hClosed ht]

/-- A projected-gradient step from a feasible point satisfies the sufficient
decrease bound when `(Lh : ℝ) < t`, even for a nonconvex feasible set. -/
theorem Set.projected_gradient_decrease {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {Lh : ℝ≥0}
    (hNonempty : X.Nonempty) (hClosed : IsClosed X) (hNonconvex : ¬ Convex ℝ X)
    (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith Lh (gradient h))
    {t : ℝ} (ht : (Lh : ℝ) < t) {u uNext : EuclideanSpace ℝ (Fin d)} (hu : u ∈ X)
    (huNext : uNext ∈ X.metricProjection (u - t⁻¹ • gradient h u)) :
    h uNext ≤ h u - ((t - (Lh : ℝ)) / 2) * ‖uNext - u‖ ^ 2 := by
  -- Both points are feasible, and zero is a global lower bound for the indicator.
  have htPos := Lh.coe_nonneg.trans_lt ht
  have huZero := X.indicatorTop_of_mem u hu
  have hNextMem := ((X.mem_metricProjection_iff _ _).mp huNext).1
  have hDomain : u ∈ withTopEffectiveDomain X.indicatorTop := by
    rw [mem_withTopEffectiveDomain_iff, huZero]
    exact WithTop.coe_lt_top 0
  have hProper : WithTop.IsProper X.indicatorTop := ⟨u, mem_withTopEffectiveDomain_iff.mp hDomain⟩
  have hBounded : BddBelow (Set.range X.indicatorTop) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ X
    · rw [X.indicatorTop_of_mem x hx]
    · rw [X.indicatorTop_of_notMem x hx]
      exact le_top
  -- Apply proximal descent and remove the two zero indicator terms.
  have hProx :=
    (Moreau.mem_prox_gradient_indicatorTop_iff hNonempty hClosed hNonconvex hSmooth htPos).mpr huNext
  have hDecrease := Moreau.prox_gradient_decrease hSmooth hLip hProper
    (hClosed.isOpen_compl.lowerSemicontinuous_indicator (le_top : (0 : WithTop ℝ) ≤ ⊤))
    hBounded htPos hDomain hProx
  rw [huZero, X.indicatorTop_of_mem uNext hNextMem, add_zero, add_zero] at hDecrease
  exact WithTop.coe_le_coe.mp hDecrease

/-- For a penalty with convex real epigraph, a proximal-gradient step with `0 < t`
bounds the penalty plus the linearized smooth term using the full quadratic coefficient `t`. -/
theorem Moreau.prox_gradient_penalty_bound_of_convex {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ} {Lh : ℝ≥0}
    (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith Lh (gradient h))
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hBounded : BddBelow (Set.range σ))
    (hConvex : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | σ p.1 ≤ WithTop.some p.2})
    {t : ℝ} (ht : 0 < t) {u uNext : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ withTopEffectiveDomain σ)
    (huNext : uNext ∈ Moreau.prox σ t (u - t⁻¹ • gradient h u)) :
    σ uNext + WithTop.some (inner ℝ (uNext - u) (gradient h u)) ≤
      σ u + WithTop.some (-(t * ‖uNext - u‖ ^ 2)) := by
  -- At the gradient-step center the support slope contributes one full quadratic term.
  have hSupport := Moreau.add_inner_le_of_mem_prox_of_convex hConvex ht.le huNext hu
  have hShift : uNext - (u - t⁻¹ • gradient h u) = (uNext - u) + t⁻¹ • gradient h u := by
    abel
  have hInner : t * inner ℝ (uNext - u) (uNext - (u - t⁻¹ • gradient h u)) =
      inner ℝ (uNext - u) (gradient h u) + t * ‖uNext - u‖ ^ 2 := by
    rw [hShift, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      mul_add, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul, add_comm]
  rw [hInner, WithTop.coe_add, ← add_assoc] at hSupport
  -- Move the finite quadratic term to the right without subtracting extended values.
  have hCancel : -(t * ‖uNext - u‖ ^ 2) + t * ‖uNext - u‖ ^ 2 = 0 := neg_add_cancel _
  refine (WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := t * ‖uNext - u‖ ^ 2))).mp ?_
  rw [add_assoc (σ u), ← WithTop.coe_add, hCancel, WithTop.coe_zero, add_zero]
  exact hSupport

/-- For a convex penalty the decrease coefficient is `t - (Lh : ℝ) / 2`.
It is positive for `(Lh : ℝ) / 2 < t`, including `t = (Lh : ℝ)` when `0 < Lh`. -/
theorem Moreau.prox_gradient_decrease_of_convex {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ} {Lh : ℝ≥0}
    (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith Lh (gradient h))
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hBounded : BddBelow (Set.range σ))
    (hConvex : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | σ p.1 ≤ WithTop.some p.2})
    {t : ℝ} (ht : 0 < t) {u uNext : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ withTopEffectiveDomain σ)
    (huNext : uNext ∈ Moreau.prox σ t (u - t⁻¹ • gradient h u)) :
    WithTop.some (h uNext) + σ uNext ≤
      WithTop.some (h u - (t - (Lh : ℝ) / 2) * ‖uNext - u‖ ^ 2) + σ u := by
  -- Put the full quadratic term back into the proximal model and apply smooth descent.
  have hBound := Moreau.prox_gradient_penalty_bound_of_convex hSmooth hLip hProper hLsc hBounded hConvex ht hu huNext
  have hModel := add_le_add_left hBound (↑(t * ‖uNext - u‖ ^ 2) : WithTop ℝ)
  rw [add_assoc (σ uNext), add_assoc (σ u), ← WithTop.coe_add, ← WithTop.coe_add,
    neg_add_cancel, WithTop.coe_zero, add_zero, add_comm (σ uNext)] at hModel
  exact Moreau.descent_of_prox_model hSmooth hLip hModel
