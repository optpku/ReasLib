/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ClosedProperFunction
public import ReasLib.Optimization.Problems.ADMM.MatrixProblem
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Semicontinuity.Basic
import ReasLib.Optimization.Problems.ADMM.SubgradientGraph
import ReasLib.Optimization.Proximal.Existence
import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proximal maps in real coordinates

For a closed proper convex function on finite real coordinate vectors, adding
half the squared Euclidean distance to a center gives a unique minimizer.
The center minus the minimizer is a subgradient there, and this subgradient
condition also characterizes the minimizer.

The selected map is firmly nonexpansive for the coordinate dot product. Its
Euclidean form is nonexpansive and fixes zero when zero is a subgradient
at the origin.
-/

@[expose] public section

namespace ADMM

/-- `x` is a proximal point of `φ` with center `z`, expressed as finite
attainment of the quadratically regularized objective. -/
def IsProxPoint {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (z x : Fin n → ℝ) : Prop :=
  IsFiniteMinimizer
    (fun y ↦ φ y + ((dotProduct (y - z) (y - z) / 2 : ℝ) : EReal)) x

/-- A point is proximal exactly when the regularized objective is finite there
and no larger there than at any other point. -/
theorem isProxPoint_iff {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {z x : Fin n → ℝ} :
    IsProxPoint φ z x ↔
      ∃ r : ℝ,
        φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) = r ∧
        ∀ y, φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) ≤
          φ y + ((dotProduct (y - z) (y - z) / 2 : ℝ) : EReal) := by
  rfl

/-- A support normal equal to center minus point certifies proximal
minimality at that center. -/
lemma isProxPoint_of_subgradient_center_sub {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} {center x : Fin n → ℝ}
    (h : IsSubgradientAt φ (center - x) x) :
    IsProxPoint φ center x := by
  obtain ⟨c, hxvalue, hsupport⟩ := (isSubgradientAt_iff _ _ _).mp h
  rw [isProxPoint_iff]
  refine ⟨c + dotProduct (x - center) (x - center) / 2, ?_, ?_⟩
  · rw [hxvalue, ← EReal.coe_add]
  · intro y
    let qx := dotProduct (x - center) (x - center) / 2
    let qy := dotProduct (y - center) (y - center) / 2
    let linear := dotProduct (center - x) (y - x)
    have hself : 0 ≤ dotProduct (y - x) (y - x) := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((y - x) i)
    have hcenter : center - x = -(x - center) := by
      ext i
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring
    have hycenter : y - center = (y - x) + (x - center) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    have hquad : qx ≤ linear + qy := by
      dsimp only [qx, qy, linear]
      rw [hcenter, hycenter]
      simp only [neg_dotProduct, add_dotProduct, dotProduct_add]
      rw [dotProduct_comm (y - x) (x - center)]
      nlinarith
    have hsupported := hsupport y
    have hsupported' :=
      (EReal.addLECancellable_coe qy).add_le_add_iff_right.mpr hsupported
    calc
      φ x + (qx : EReal) ≤ φ x + ((linear + qy : ℝ) : EReal) := by
        rw [hxvalue, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        exact add_le_add_right hquad c
      _ = (φ x + (linear : EReal)) + (qy : EReal) := by
        rw [EReal.coe_add, add_assoc]
      _ ≤ φ y + (qy : EReal) := hsupported'

/-- A closed proper convex extended-real function is lower semicontinuous. -/
private lemma lowerSemicontinuous_of_closedProperConvex {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → EReal}
    (hf : IsClosedProperConvex f) : LowerSemicontinuous f := by
  exact (lowerSemicontinuous_iff_isClosed_real_epigraph f).2 hf.epigraph_closed

/-- A closed proper convex extended-real function has a continuous affine minorant. -/
private lemma exists_continuousAffineMinorant_of_closedProperConvex {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → EReal}
    (hf : IsClosedProperConvex f) :
    ∃ l : X →L[ℝ] ℝ, ∃ c : ℝ, ∀ x, ((l x + c : ℝ) : EReal) ≤ f x := by
  obtain ⟨x, hx⟩ := hf.exists_ne_top
  have hproper : IsProperExtendedRealFunction f :=
    ⟨hf.ne_bot, ⟨x, mem_effective_domain_iff_ne_top.mpr hx⟩⟩
  exact exists_affine_minorant_of_proper_closed_convex f hproper
    (lowerSemicontinuous_of_closedProperConvex hf) hf.epigraph_convex

/-- The squared supremum norm of a finite real vector is bounded by its self dot product. -/
private lemma norm_sq_le_dotProduct_self {n : ℕ} (x : Fin n → ℝ) :
    ‖x‖ ^ 2 ≤ dotProduct x x := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl hempty =>
      -- With no coordinates, both sides vanish.
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
  | inr _ =>
      -- A coordinate attaining the supremum norm contributes its square to the sum.
      obtain ⟨i, hi⟩ := (IsGreatest.pi_norm x).1
      have hterm : x i * x i ≤ dotProduct x x := by
        unfold dotProduct
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      calc
        ‖x‖ ^ 2 = ‖x i‖ ^ 2 := (congrArg (fun r : ℝ ↦ r ^ 2) hi).symm
        _ = x i * x i := by rw [Real.norm_eq_abs, sq_abs, pow_two]
        _ ≤ dotProduct x x := hterm

/-- Quadratic regularization preserves lower semicontinuity of a closed proper convex function. -/
private lemma regularizedLowerSemicontinuous {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z : Fin n → ℝ) :
    LowerSemicontinuous
      (fun x ↦ φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal)) := by
  -- The real quadratic term is continuous, hence so is its coercion to `EReal`.
  have hquadraticReal :
      Continuous (fun x : Fin n → ℝ ↦ dotProduct (x - z) (x - z) / 2) :=
    ((continuous_id.sub continuous_const).dotProduct
      (continuous_id.sub continuous_const)).div_const 2
  have hquadratic :
      Continuous
        (fun x : Fin n → ℝ ↦ ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp hquadraticReal
  -- Addition is continuous at every relevant pair because neither summand is bottom.
  exact (lowerSemicontinuous_of_closedProperConvex hφ).add'
    hquadratic.lowerSemicontinuous fun x ↦
      EReal.continuousAt_add (.inr (by simp)) (.inl (hφ.ne_bot x))

/-- Every real sublevel of a quadratically regularized closed proper convex function is compact. -/
private lemma regularizedSublevel_isCompact {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z : Fin n → ℝ) (M : ℝ) :
    IsCompact
      {x | φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) ≤ (M : EReal)} := by
  classical
  -- Lower semicontinuity closes the sublevel; it remains to prove a uniform radius bound.
  rw [Metric.isCompact_iff_isClosed_bounded]
  constructor
  · exact (regularizedLowerSemicontinuous hφ z).isClosed_preimage M
  · obtain ⟨l, c, hminor⟩ := exists_continuousAffineMinorant_of_closedProperConvex hφ
    let C := |M - c + ‖l‖ * ‖z‖|
    let R := 2 * ‖l‖ + 2 * C + 1
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R + ‖z‖, fun x hx ↦ ?_⟩
    let q := dotProduct (x - z) (x - z) / 2
    have hsum : ((l x + c + q : ℝ) : EReal) ≤ (M : EReal) := by
      calc
        ((l x + c + q : ℝ) : EReal) = (l x + c : EReal) + (q : EReal) := by
          exact EReal.coe_add (l x + c) q
        _ ≤ φ x + (q : EReal) :=
          (EReal.addLECancellable_coe q).add_le_add_iff_right.mpr (hminor x)
        _ ≤ (M : EReal) := hx
    have hreal : l x + c + q ≤ M := EReal.coe_le_coe_iff.mp hsum
    have hlower : -‖l‖ * ‖x‖ ≤ l x := by
      calc
        -‖l‖ * ‖x‖ ≤ -|l x| := by
          have hop := l.le_opNorm x
          rw [Real.norm_eq_abs] at hop
          linarith
        _ ≤ l x := neg_abs_le (l x)
    have hnormx : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
      calc
        ‖x‖ = ‖(x - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
    have hdot : ‖x - z‖ ^ 2 ≤ dotProduct (x - z) (x - z) :=
      norm_sq_le_dotProduct_self (x - z)
    have hcoercive :
        ‖x - z‖ ^ 2 ≤ 2 * ‖l‖ * ‖x - z‖ + 2 * C := by
      have hC : M - c + ‖l‖ * ‖z‖ ≤ C := le_abs_self _
      have hl_nonneg : 0 ≤ ‖l‖ := norm_nonneg l
      dsimp only [q] at hreal
      nlinarith
    have hradius : ‖x - z‖ ≤ R := by
      have hC_nonneg : 0 ≤ C := abs_nonneg _
      have hl_nonneg : 0 ≤ ‖l‖ := norm_nonneg l
      have hr_nonneg : 0 ≤ ‖x - z‖ := norm_nonneg _
      by_contra hnot
      have hlarge : R < ‖x - z‖ := lt_of_not_ge hnot
      dsimp only [R] at hlarge ⊢
      nlinarith [sq_nonneg (‖x - z‖ - (2 * ‖l‖ + 1))]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hnormx.trans (by linarith)

/-- The self dot product of an average has the parallelogram midpoint defect. -/
private lemma dotProduct_average {n : ℕ} (a b : Fin n → ℝ) :
    dotProduct ((2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • b)
          ((2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • b) / 2 =
      (dotProduct a a / 2 + dotProduct b b / 2) / 2 -
        dotProduct (a - b) (a - b) / 8 := by
  -- Bilinearity reduces the identity to scalar arithmetic.
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    sub_dotProduct, dotProduct_sub, smul_eq_mul]
  rw [dotProduct_comm a b]
  ring

/-- The squared-distance regularizer has the standard strict midpoint defect. -/
private lemma quadraticRegularizer_midpoint {n : ℕ}
    (x y z : Fin n → ℝ) :
    dotProduct
          ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y - z)
          ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y - z) / 2 =
      (dotProduct (x - z) (x - z) / 2 +
          dotProduct (y - z) (y - z) / 2) / 2 -
        dotProduct (x - y) (x - y) / 8 := by
  -- Rewrite the midpoint and difference through the two centered vectors.
  have hmid :
      (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y - z =
        (2 : ℝ)⁻¹ • (x - z) + (2 : ℝ)⁻¹ • (y - z) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiff : x - y = (x - z) - (y - z) := by
    ext i
    simp only [Pi.sub_apply]
    ring
  rw [hmid, hdiff]
  exact dotProduct_average (x - z) (y - z)

/-- Two proximal points of a closed proper convex function at one center coincide. -/
private lemma isProxPoint_eq {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) {z x y : Fin n → ℝ}
    (hx : IsProxPoint φ z x) (hy : IsProxPoint φ z y) : x = y := by
  -- Record finite objective values and global minimality at the two points.
  obtain ⟨rx, hxvalue, hxmin⟩ := isProxPoint_iff.mp hx
  obtain ⟨ry, hyvalue, hymin⟩ := isProxPoint_iff.mp hy
  by_contra hxy
  let qx := dotProduct (x - z) (x - z) / 2
  let qy := dotProduct (y - z) (y - z) / 2
  let xm := (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y
  let qm := dotProduct (xm - z) (xm - z) / 2
  -- Cancelling the finite quadratic terms puts both points in the epigraph at real heights.
  have hφx : φ x = ((rx - qx : ℝ) : EReal) := by
    have hxvalue' : φ x + (qx : EReal) = (rx : EReal) := by
      simpa only [qx] using hxvalue
    have hcancel := congrArg (fun a : EReal ↦ a - (qx : EReal)) hxvalue'
    simpa only [EReal.add_sub_cancel_right, ← EReal.coe_sub] using hcancel
  have hφy : φ y = ((ry - qy : ℝ) : EReal) := by
    have hyvalue' : φ y + (qy : EReal) = (ry : EReal) := by
      simpa only [qy] using hyvalue
    have hcancel := congrArg (fun a : EReal ↦ a - (qy : EReal)) hyvalue'
    simpa only [EReal.add_sub_cancel_right, ← EReal.coe_sub] using hcancel
  have hxepi : (x, rx - qx) ∈ {p : (Fin n → ℝ) × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    change φ x ≤ ((rx - qx : ℝ) : EReal)
    rw [hφx]
  have hyepi : (y, ry - qy) ∈ {p : (Fin n → ℝ) × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    change φ y ≤ ((ry - qy : ℝ) : EReal)
    rw [hφy]
  have hmepi := hφ.epigraph_convex hxepi hyepi
      (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
      (show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num)
  have hφmid :
      φ xm ≤ (((2 : ℝ)⁻¹ * (rx - qx) + (2 : ℝ)⁻¹ * (ry - qy) : ℝ) : EReal) := by
    simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add,
      Prod.fst, Prod.snd, smul_eq_mul, invOf_eq_inv, div_eq_mul_inv, xm,
      add_mul] using hmepi
  -- The positive midpoint defect makes the midpoint objective strictly smaller.
  have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hdefect_pos : 0 < dotProduct (x - y) (x - y) := by
    have hnonneg : 0 ≤ dotProduct (x - y) (x - y) := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((x - y) i)
    have hne : dotProduct (x - y) (x - y) ≠ 0 := by
      intro hzero
      exact hdiff_ne (dotProduct_self_eq_zero.mp hzero)
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hqmid :
      qm = (qx + qy) / 2 - dotProduct (x - y) (x - y) / 8 := by
    simpa only [qm, qx, qy, xm] using quadraticRegularizer_midpoint x y z
  have hmid_upper :
      φ xm + (qm : EReal) < (((rx + ry) / 2 : ℝ) : EReal) := by
    have hadd := (EReal.addLECancellable_coe qm).add_le_add_iff_right.mpr hφmid
    have hreal :
        (2 : ℝ)⁻¹ * (rx - qx) + (2 : ℝ)⁻¹ * (ry - qy) + qm <
          (rx + ry) / 2 := by
      rw [hqmid]
      nlinarith
    exact hadd.trans_lt (by
      rw [← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.mpr hreal)
  -- Both alleged minima lie below the midpoint, contradicting the strict upper bound.
  have hrx : (rx : EReal) ≤ φ xm + (qm : EReal) := by
    rw [← hxvalue]
    exact hxmin xm
  have hry : (ry : EReal) ≤ φ xm + (qm : EReal) := by
    rw [← hyvalue]
    exact hymin xm
  have hrx_real : rx < (rx + ry) / 2 :=
    EReal.coe_lt_coe_iff.mp (hrx.trans_lt hmid_upper)
  have hry_real : ry < (rx + ry) / 2 :=
    EReal.coe_lt_coe_iff.mp (hry.trans_lt hmid_upper)
  linarith

/-- A closed proper convex extended-real function on a finite-dimensional
coordinate space has a unique proximal point at every center. -/
theorem existsUnique_isProxPoint {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z : Fin n → ℝ) :
    ∃! x, IsProxPoint φ z x := by
  classical
  -- A finite point supplies a nonempty compact sublevel of the regularized objective.
  obtain ⟨x₀, hx₀_top⟩ := hφ.exists_ne_top
  let r₀ := (φ x₀).toReal
  let q₀ := dotProduct (x₀ - z) (x₀ - z) / 2
  let M := r₀ + q₀
  have hx₀_coe : (r₀ : EReal) = φ x₀ := EReal.coe_toReal hx₀_top (hφ.ne_bot x₀)
  have hx₀_value :
      φ x₀ + ((dotProduct (x₀ - z) (x₀ - z) / 2 : ℝ) : EReal) = (M : EReal) := by
    rw [← hx₀_coe]
    exact EReal.coe_add r₀ q₀
  have hx₀_mem :
      x₀ ∈ {x | φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) ≤
        (M : EReal)} := by
    rw [Set.mem_ofPred_eq, hx₀_value]
  obtain ⟨x, hxsublevel, hxminSublevel⟩ :=
    LowerSemicontinuousOn.exists_isMinOn
      ⟨x₀, hx₀_mem⟩ (regularizedSublevel_isCompact hφ z M)
      ((regularizedLowerSemicontinuous hφ z).lowerSemicontinuousOn
        {a | φ a + ((dotProduct (a - z) (a - z) / 2 : ℝ) : EReal) ≤ (M : EReal)})
  -- Outside the chosen sublevel, its defining bound globalizes the compact minimum.
  have hxmin : ∀ y,
      φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) ≤
        φ y + ((dotProduct (y - z) (y - z) / 2 : ℝ) : EReal) := by
    intro y
    by_cases hy :
        φ y + ((dotProduct (y - z) (y - z) / 2 : ℝ) : EReal) ≤ (M : EReal)
    · exact hxminSublevel hy
    · exact hxsublevel.trans (le_of_lt (lt_of_not_ge hy))
  -- The attained value is real because the objective is neither top nor bottom.
  let r :=
    (φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal)).toReal
  have hx_top :
      φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top M) hxsublevel
  have hx_bot :
      φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) ≠ ⊥ := by
    exact EReal.add_ne_bot_iff.mpr ⟨hφ.ne_bot x, EReal.coe_ne_bot _⟩
  have hx_coe :
      (r : EReal) =
        φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) :=
    EReal.coe_toReal hx_top hx_bot
  have hxprox : IsProxPoint φ z x := by
    rw [isProxPoint_iff]
    exact ⟨r, hx_coe.symm, hxmin⟩
  refine ⟨x, hxprox, fun y hyprox ↦ ?_⟩
  -- Strict midpoint convexity gives uniqueness of the attained minimizer.
  exact isProxPoint_eq hφ hyprox hxprox

/-- The quadratically regularized objective has a finite real value at a proximal point. -/
private theorem proximalValue_isReal {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {z x : Fin n → ℝ} (hx : IsProxPoint φ z x) :
    ∃ r : ℝ,
      φ x + ((dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) = r := by
  -- The finite-value component is exactly the first projection of the
  -- proximal characterization.
  exact (isProxPoint_iff.mp hx).imp fun r h ↦ h.1

/-- The objective has a finite real value at every proximal point. -/
private theorem proximalObjective_isReal {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {z x : Fin n → ℝ} (hx : IsProxPoint φ z x) :
    ∃ r : ℝ, φ x = r := by
  -- First expose the finite regularized value supplied by proximality.
  obtain ⟨s, hs⟩ := proximalValue_isReal hx
  let q := dotProduct (x - z) (x - z) / 2
  -- Subtracting the finite quadratic term leaves a finite objective value.
  refine ⟨s - q, ?_⟩
  have hs' : φ x + (q : EReal) = (s : EReal) := by
    simpa only [q] using hs
  have hcancel := congrArg (fun a : EReal ↦ a - (q : EReal)) hs'
  simpa only [EReal.add_sub_cancel_right, ← EReal.coe_sub] using hcancel

/-- Convexity bounds an extended-real objective on a segment joining two
points where the objective is finite. -/
private lemma convexObjective_segmentBound {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsClosedProperConvex φ)
    {x y : Fin n → ℝ} (hx_top : φ x ≠ ⊤) (hy_top : φ y ≠ ⊤)
    {t : ℝ} (ht_zero : 0 ≤ t) (ht_one : t ≤ 1) :
    φ ((1 - t) • x + t • y) ≤
      (((1 - t) * (φ x).toReal + t * (φ y).toReal : ℝ) : EReal) := by
  -- Realize both finite values as points of the closed convex epigraph.
  have hx : (x, (φ x).toReal) ∈
      {p : (Fin n → ℝ) × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq, EReal.coe_toReal hx_top (hφ.ne_bot x), le_refl]
  have hy : (y, (φ y).toReal) ∈
      {p : (Fin n → ℝ) × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq, EReal.coe_toReal hy_top (hφ.ne_bot y), le_refl]
  have hweights : 1 - t + t = 1 := by
    ring
  have hconvex := hφ.epigraph_convex hx hy (sub_nonneg.mpr ht_one) ht_zero hweights
  -- Project the epigraph segment inequality to its objective coordinate.
  simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_mk,
    smul_eq_mul, one_mul, EReal.coe_toReal hx_top (hφ.ne_bot x),
    EReal.coe_toReal hy_top (hφ.ne_bot y)] using hconvex

/-- Proximal minimality for a closed proper convex objective yields the real
support inequality at every finite comparison point. -/
private lemma proximalPoint_supportingInequality {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsClosedProperConvex φ)
    {center x y : Fin n → ℝ} (hx : IsProxPoint φ center x)
    (hy_top : φ y ≠ ⊤) :
    (φ x).toReal - (φ y).toReal ≤
      dotProduct (center - x) (x - y) := by
  obtain ⟨_, _, hxmin⟩ := isProxPoint_iff.mp hx
  obtain ⟨cx, hφx⟩ := proximalObjective_isReal hx
  have hx_top : φ x ≠ ⊤ := by
    rw [hφx]
    exact EReal.coe_ne_top cx
  -- Compare the minimizer with points that approach it along the segment to `y`.
  have hbound : ∀ k : ℕ,
      (φ x).toReal - (φ y).toReal ≤
        dotProduct (center - x) (x - y) +
          (1 / ((k : ℝ) + 1)) * (dotProduct (y - x) (y - x) / 2) := by
    intro k
    let t : ℝ := 1 / ((k : ℝ) + 1)
    have ht_pos : 0 < t := by
      dsimp [t]
      positivity
    have ht_one : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one]
      · norm_num
      · positivity
    let q : Fin n → ℝ := (1 - t) • x + t • y
    have hsegment : φ q ≤
        (((1 - t) * (φ x).toReal + t * (φ y).toReal : ℝ) : EReal) := by
      exact convexObjective_segmentBound hφ hx_top hy_top ht_pos.le ht_one
    have hereal := (hxmin q).trans (add_le_add_left hsegment _)
    have hreal :
        (φ x).toReal + dotProduct (x - center) (x - center) / 2 ≤
          ((1 - t) * (φ x).toReal + t * (φ y).toReal) +
            dotProduct (q - center) (q - center) / 2 := by
      have hereal' :
          ((φ x).toReal : EReal) +
              ((dotProduct (x - center) (x - center) / 2 : ℝ) : EReal) ≤
            (((1 - t) * (φ x).toReal + t * (φ y).toReal : ℝ) : EReal) +
              ((dotProduct (q - center) (q - center) / 2 : ℝ) : EReal) := by
        calc
          ((φ x).toReal : EReal) +
                ((dotProduct (x - center) (x - center) / 2 : ℝ) : EReal) =
              φ x + ((dotProduct (x - center) (x - center) / 2 : ℝ) : EReal) := by
                rw [EReal.coe_toReal hx_top (hφ.ne_bot x)]
          _ ≤ _ := hereal
      apply EReal.coe_le_coe_iff.mp
      simpa only [← EReal.coe_add] using hereal'
    have hq_sub : q - center = (x - center) + t • (y - x) := by
      dsimp [q]
      module
    have hlinear :
        dotProduct (x - center) (y - x) =
          dotProduct (center - x) (x - y) := by
      simp only [sub_dotProduct, dotProduct_sub]
      ring
    have hquadratic :
        dotProduct (q - center) (q - center) / 2 =
          dotProduct (x - center) (x - center) / 2 +
            t * dotProduct (center - x) (x - y) +
              t ^ 2 * (dotProduct (y - x) (y - x) / 2) := by
      rw [hq_sub]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm (y - x) (x - center), hlinear]
      ring
    rw [hquadratic] at hreal
    have hscaled :
        t * ((φ x).toReal - (φ y).toReal) ≤
          t * (dotProduct (center - x) (x - y) +
            t * (dotProduct (y - x) (y - x) / 2)) := by
      linarith only [hreal]
    exact le_of_mul_le_mul_left hscaled ht_pos
  -- Let the quadratic segment remainder tend to zero.
  have htendsto : Filter.Tendsto
      (fun k : ℕ ↦ dotProduct (center - x) (x - y) +
        (1 / ((k : ℝ) + 1)) * (dotProduct (y - x) (y - x) / 2))
      Filter.atTop (nhds (dotProduct (center - x) (x - y))) := by
    have hconst : Filter.Tendsto
        (fun _ : ℕ ↦ dotProduct (center - x) (x - y)) Filter.atTop
        (nhds (dotProduct (center - x) (x - y))) := tendsto_const_nhds
    simpa only [zero_mul, add_zero] using
      hconst.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
        (dotProduct (y - x) (y - x) / 2))
  exact ge_of_tendsto' htendsto hbound

/-- A proximal point of a closed proper convex objective has subgradient equal
to its center minus the proximal point. -/
theorem subgradient_of_proxPoint {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsClosedProperConvex φ)
    {center x : Fin n → ℝ} (hx : IsProxPoint φ center x) :
    IsSubgradientAt φ (center - x) x := by
  obtain ⟨c, hφx⟩ := proximalObjective_isReal hx
  refine ⟨c, hφx, ?_⟩
  intro y
  by_cases hy_top : φ y = ⊤
  · rw [hy_top]
    exact le_top
  · have hsupport := proximalPoint_supportingInequality hφ hx hy_top
    have hx_toReal : (φ x).toReal = c := by
      rw [hφx]
      exact EReal.toReal_coe c
    have hy_value : φ y = ((φ y).toReal : EReal) := by
      exact (EReal.coe_toReal hy_top (hφ.ne_bot y)).symm
    have hreverse : x - y = -(y - x) := by
      ext i
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring
    rw [hφx, hy_value, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [hx_toReal, hreverse, dotProduct_neg] at hsupport
    linarith

/-- The selected unique minimizer of a closed proper convex objective plus half the
squared coordinate distance to the center. -/
noncomputable def proximalMap {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z : Fin m → ℝ) : Fin m → ℝ :=
  (existsUnique_isProxPoint hφ z).exists.choose

/-- The selected point attains the finite minimum of the regularized objective. -/
theorem proximalMap_spec {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z : Fin m → ℝ) :
    IsProxPoint φ z (proximalMap hφ z) :=
  (existsUnique_isProxPoint hφ z).exists.choose_spec

/-- The center minus the selected proximal point is a subgradient at that point. -/
theorem proximalMap_subgradient {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z : Fin m → ℝ) :
    IsSubgradientAt φ (z - proximalMap hφ z) (proximalMap hφ z) :=
  subgradient_of_proxPoint hφ (proximalMap_spec hφ z)

/-- A point with subgradient equal to the center minus that point is the selected proximal point. -/
theorem proximalMap_eq_of_subgradient {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) {z x : Fin m → ℝ}
    (hx : IsSubgradientAt φ (z - x) x) : proximalMap hφ z = x :=
  (existsUnique_isProxPoint hφ z).unique (proximalMap_spec hφ z)
    (isProxPoint_of_subgradient_center_sub hx)

/-- If zero is a subgradient at zero, the proximal map fixes zero. -/
theorem proximalMap_zero {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (hzero : IsSubgradientAt φ 0 0) :
    proximalMap hφ 0 = 0 :=
  proximalMap_eq_of_subgradient hφ (by simpa using hzero)

/-- The proximal map is firmly nonexpansive for the coordinate dot product. -/
theorem proximalMap_firm {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z w : Fin m → ℝ) :
    dotProduct (proximalMap hφ z - proximalMap hφ w)
        (proximalMap hφ z - proximalMap hφ w) ≤
      dotProduct (z - w) (proximalMap hφ z - proximalMap hφ w) := by
  have h := ADMM.ConvergenceProof.subgradient_monotone
    (proximalMap_subgradient hφ z) (proximalMap_subgradient hφ w)
  simp only [sub_dotProduct, dotProduct_sub] at h ⊢
  linarith

/-- The proximal map does not increase squared distances measured by the coordinate dot product. -/
theorem proximalMap_square_nonexpansive {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z w : Fin m → ℝ) :
    dotProduct (proximalMap hφ z - proximalMap hφ w)
        (proximalMap hφ z - proximalMap hφ w) ≤
      dotProduct (z - w) (z - w) := by
  let a := z - w
  let b := proximalMap hφ z - proximalMap hφ w
  have hb : 0 ≤ dotProduct b b :=
    Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (b i))
  have hfirm : dotProduct b b ≤ dotProduct a b := proximalMap_firm hφ z w
  have hcs : dotProduct a b ^ 2 ≤ dotProduct a a * dotProduct b b := by
    simpa only [dotProduct, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  change dotProduct b b ≤ dotProduct a a
  by_cases hb0 : dotProduct b b = 0
  · rw [hb0]
    exact Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (a i))
  · have hbp : 0 < dotProduct b b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hsq : dotProduct b b * dotProduct b b ≤ dotProduct a b ^ 2 := by
      rw [pow_two]
      exact mul_self_le_mul_self hb hfirm
    exact le_of_mul_le_mul_right (hsq.trans hcs) hbp

/-- The proximal map is nonexpansive in the Euclidean norm on its coordinate space. -/
theorem proximalMap_euclidean_nonexpansive {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (z w : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (proximalMap hφ z - proximalMap hφ w) : EuclideanSpace ℝ (Fin m))‖ ≤
      ‖(WithLp.toLp 2 (z - w) : EuclideanSpace ℝ (Fin m))‖ := by
  have h := proximalMap_square_nonexpansive hφ z w
  have hs (x : Fin m → ℝ) :
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ ^ 2 = dotProduct x x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, pow_two]
  rw [← hs _, ← hs _] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 (proximalMap hφ z - proximalMap hφ w) :
    EuclideanSpace ℝ (Fin m)), norm_nonneg (WithLp.toLp 2 (z - w) :
    EuclideanSpace ℝ (Fin m))]

end ADMM

namespace ADMM.UnitCircle.Causal

/-- The selected proximal map of a closed proper convex objective, transported
from real coordinates to Euclidean space. -/
noncomputable def proximalMapEuclidean {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (ADMM.proximalMap hφ (WithLp.ofLp x))

/-- The proximal map of a closed proper convex objective is nonexpansive in Euclidean distance. -/
theorem proximalMapEuclidean_nonexpansive {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (x y : EuclideanSpace ℝ (Fin m)) :
    ‖proximalMapEuclidean hφ x - proximalMapEuclidean hφ y‖ ≤ ‖x - y‖ := by
  simpa only [proximalMapEuclidean, WithLp.toLp_sub, WithLp.ofLp_sub,
    WithLp.toLp_ofLp] using
    ADMM.proximalMap_euclidean_nonexpansive hφ (WithLp.ofLp x) (WithLp.ofLp y)

/-- The Euclidean proximal map fixes zero when zero is a subgradient there. -/
@[simp] theorem proximalMapEuclidean_zero {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (hzero : IsSubgradientAt φ 0 0) :
    proximalMapEuclidean hφ 0 = 0 := by
  simp [proximalMapEuclidean, ADMM.proximalMap_zero hφ hzero]

end ADMM.UnitCircle.Causal
