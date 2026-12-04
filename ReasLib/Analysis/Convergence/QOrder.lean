/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Q-order and successive error ratios

For a convergent sequence, a lower Q-order bound compares the next norm error
to a power of the current error on a tail where the current error is positive.
The module characterizes this bound using a finite limsup of error ratios
and defines Q-order as the extended supremum of admissible exponents. These
bounds are invariant under nonzero real scaling and linear isometries.

The module also studies limits of successive error ratios, including
Q-linear, Q-superlinear, and Q-quadratic convergence. Positive ratio limits
give eventual nonvanishing of the current error and eventual power bounds.
-/

public section

universe u

open scoped Topology

namespace QConvergence

variable {E : Type u} [NormedAddCommGroup E]

/-- The norm error of the `k`th term of a sequence relative to its proposed limit. -/
def error (x : ℕ → E) (xStar : E) (k : ℕ) : ℝ :=
  ‖x k - xStar‖

/-- Evaluating the error gives the distance-like norm from the proposed limit. -/
theorem error_apply (x : ℕ → E) (xStar : E) (k : ℕ) :
    error x xStar k = ‖x k - xStar‖ := by
  -- Unfold the scalar error at the requested index.
  rfl

/-- A sequence has Q-order at least `p` at `xStar` when it converges to `xStar`, eventually differs
from `xStar`, and its next error is eventually `O(error ^ p)`. -/
def HasOrderAtLeast (x : ℕ → E) (xStar : E) (p : ℝ) : Prop :=
  Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
    (∀ᶠ k in Filter.atTop, x k ≠ xStar) ∧
      1 ≤ p ∧
        Asymptotics.IsBigO Filter.atTop (fun k ↦ error x xStar (k + 1))
          (fun k ↦ error x xStar k ^ p)

/-- Q-order at least `p` is equivalently witnessed by one positive constant that
controls every sufficiently late adjacent pair. -/
theorem hasOrderAtLeast_iff (x : ℕ → E) (xStar : E) (p : ℝ) :
    HasOrderAtLeast x xStar p ↔
      Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
        (∀ᶠ k in Filter.atTop, x k ≠ xStar) ∧
          1 ≤ p ∧
            ∃ C > 0, ∀ᶠ k in Filter.atTop,
              error x xStar (k + 1) ≤ C * error x xStar k ^ p := by
  -- The Big-O norm bound is the desired estimate because both error terms are nonnegative.
  simp only [HasOrderAtLeast, Asymptotics.isBigO_iff', Real.norm_eq_abs,
    abs_of_nonneg, error_apply, norm_nonneg, Real.rpow_nonneg]

/-- The eventual power estimate is equivalently expressed by finiteness of the
extended-nonnegative-real limsup of adjacent error ratios. -/
theorem hasOrderAtLeast_iff_limsup_lt_top (x : ℕ → E) (xStar : E) (p : ℝ) :
    HasOrderAtLeast x xStar p ↔
      Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
        (∀ᶠ k in Filter.atTop, x k ≠ xStar) ∧
          1 ≤ p ∧
            Filter.limsup
                (fun k ↦ ENNReal.ofReal
                  (error x xStar (k + 1) / error x xStar k ^ p))
                Filter.atTop < ⊤ := by
  rw [hasOrderAtLeast_iff]
  constructor
  · rintro ⟨hx, hne, hp, C, hC, hbound⟩
    refine ⟨hx, hne, hp, ?_⟩
    have hdenom : ∀ᶠ k in Filter.atTop, 0 < error x xStar k ^ p := by
      filter_upwards [hne] with k hk
      have herr : 0 < error x xStar k := by
        rw [error_apply]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hk)
      exact Real.rpow_pos_of_pos herr p
    have hratio : ∀ᶠ k in Filter.atTop,
        ENNReal.ofReal (error x xStar (k + 1) / error x xStar k ^ p) ≤
          ENNReal.ofReal C := by
      -- Divide the eventual power estimate by its positive denominator.
      filter_upwards [hbound, hdenom] with k hk hkpos
      rw [ENNReal.ofReal_le_ofReal_iff hC.le]
      exact (div_le_iff₀ hkpos).2 hk
    -- A finite eventual upper bound gives a finite limsup.
    exact (Filter.limsup_le_of_le (h := hratio)).trans_lt ENNReal.ofReal_lt_top
  · rintro ⟨hx, hne, hp, hlim⟩
    refine ⟨hx, hne, hp, ?_⟩
    refine ⟨(Filter.limsup
        (fun k ↦ ENNReal.ofReal
          (error x xStar (k + 1) / error x xStar k ^ p))
        Filter.atTop).toReal + 1, by positivity, ?_⟩
    have hlim_ne_top : Filter.limsup
        (fun k ↦ ENNReal.ofReal
          (error x xStar (k + 1) / error x xStar k ^ p))
        Filter.atTop ≠ ⊤ := ne_of_lt hlim
    have hstrict : Filter.limsup
        (fun k ↦ ENNReal.ofReal
          (error x xStar (k + 1) / error x xStar k ^ p))
        Filter.atTop < ENNReal.ofReal
          ((Filter.limsup
            (fun k ↦ ENNReal.ofReal
              (error x xStar (k + 1) / error x xStar k ^ p))
            Filter.atTop).toReal + 1) := by
      calc
        Filter.limsup
            (fun k ↦ ENNReal.ofReal
              (error x xStar (k + 1) / error x xStar k ^ p))
            Filter.atTop = ENNReal.ofReal
              ((Filter.limsup
                (fun k ↦ ENNReal.ofReal
                  (error x xStar (k + 1) / error x xStar k ^ p))
                Filter.atTop).toReal) := (ENNReal.ofReal_toReal hlim_ne_top).symm
        _ < ENNReal.ofReal
              ((Filter.limsup
                (fun k ↦ ENNReal.ofReal
                  (error x xStar (k + 1) / error x xStar k ^ p))
                Filter.atTop).toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    have hratio : ∀ᶠ k in Filter.atTop,
        ENNReal.ofReal (error x xStar (k + 1) / error x xStar k ^ p) <
          ENNReal.ofReal
            ((Filter.limsup
              (fun j ↦ ENNReal.ofReal
                (error x xStar (j + 1) / error x xStar j ^ p))
              Filter.atTop).toReal + 1) :=
      Filter.eventually_lt_of_limsup_lt hstrict
    filter_upwards [hne, hratio] with k hk hkrat
    have herr : 0 < error x xStar k := by
      rw [error_apply]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hk)
    have hdenom : 0 < error x xStar k ^ p := Real.rpow_pos_of_pos herr p
    have hreal : error x xStar (k + 1) / error x xStar k ^ p <
        (Filter.limsup
          (fun j ↦ ENNReal.ofReal
            (error x xStar (j + 1) / error x xStar j ^ p))
          Filter.atTop).toReal + 1 := by
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hkrat
    -- Enlarge the limsup's real value by one and clear the positive denominator.
    exact (div_le_iff₀ hdenom).1 hreal.le

/-- Every exponent between one and an admissible exponent is also admissible. -/
theorem HasOrderAtLeast.mono {x : ℕ → E} {xStar : E} {p q : ℝ}
    (hp : HasOrderAtLeast x xStar p) (hq_one : 1 ≤ q) (hqp : q ≤ p) :
    HasOrderAtLeast x xStar q := by
  rw [hasOrderAtLeast_iff] at hp ⊢
  rcases hp with ⟨hx, hne, hp_one, C, hC, hbound⟩
  have herror : Filter.Tendsto (fun k ↦ error x xStar k) Filter.atTop (𝓝 0) := by
    -- Continuity of subtraction and norm transports convergence to the scalar error.
    simpa only [error_apply, sub_self, norm_zero] using
      (hx.sub (tendsto_const_nhds (x := xStar))).norm
  have hsmall : ∀ᶠ k in Filter.atTop, error x xStar k ≤ 1 :=
    herror.eventually_le_const zero_lt_one
  refine ⟨hx, hne, hq_one, C, hC, ?_⟩
  filter_upwards [hbound, hsmall] with k hk hk_one
  have hpow : error x xStar k ^ p ≤ error x xStar k ^ q :=
    Real.rpow_le_rpow_of_exponent_ge'
      (by rw [error_apply]; exact norm_nonneg _) hk_one (zero_le_one.trans hq_one) hqp
  -- On the eventual unit ball, lowering the exponent only enlarges the right-hand side.
  exact hk.trans (mul_le_mul_of_nonneg_left hpow hC.le)

/-- The real exponents for which a sequence has the corresponding lower Q-order bound. -/
def admissibleExponents (x : ℕ → E) (xStar : E) : Set ℝ :=
  {p | HasOrderAtLeast x xStar p}

/-- Membership among admissible exponents is exactly the Q-order-at-least predicate. -/
theorem mem_admissibleExponents (x : ℕ → E) (xStar : E) (p : ℝ) :
    p ∈ admissibleExponents x xStar ↔ HasOrderAtLeast x xStar p := by
  -- Membership reduces to the defining predicate of the set.
  rfl

/-- The Q-order is the extended supremum of the admissible real exponents. -/
noncomputable def order (x : ℕ → E) (xStar : E) : ENNReal :=
  sSup (ENNReal.ofReal '' admissibleExponents x xStar)

/-- The Q-order is explicitly the extended supremum of the admissible exponents. -/
theorem order_def (x : ℕ → E) (xStar : E) :
    order x xStar = sSup (ENNReal.ofReal '' admissibleExponents x xStar) := by
  -- Expose the supremum used to define the Q-order.
  rfl

/-- A sequence has Q-order one exactly when exponent one is admissible and every
strictly larger real exponent is inadmissible. -/
theorem order_eq_one_iff (x : ℕ → E) (xStar : E) :
    order x xStar = 1 ↔
      HasOrderAtLeast x xStar 1 ∧ ∀ p : ℝ, 1 < p → ¬HasOrderAtLeast x xStar p := by
  rw [order_def]
  constructor
  · intro horder
    have hpositive : 0 < sSup (ENNReal.ofReal '' admissibleExponents x xStar) := by
      rw [horder]
      exact zero_lt_one
    obtain ⟨a, ha, ha_pos⟩ := lt_sSup_iff.mp hpositive
    rcases ha with ⟨p, hp_mem, rfl⟩
    have hp_order : HasOrderAtLeast x xStar p :=
      (mem_admissibleExponents x xStar p).mp hp_mem
    have hp_one : 1 ≤ p := ((hasOrderAtLeast_iff x xStar p).mp hp_order).2.2.1
    refine ⟨hp_order.mono le_rfl hp_one, ?_⟩
    intro q hq hq_order
    have hq_mem : ENNReal.ofReal q ∈ ENNReal.ofReal '' admissibleExponents x xStar :=
      ⟨q, (mem_admissibleExponents x xStar q).mpr hq_order, rfl⟩
    have hq_le : ENNReal.ofReal q ≤ 1 := (le_sSup hq_mem).trans_eq horder
    have hq_gt : 1 < ENNReal.ofReal q := by
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    -- Any admissible exponent above one would force the supremum above one.
    exact (not_lt_of_ge hq_le hq_gt).elim
  · rintro ⟨hone, hno_larger⟩
    apply le_antisymm
    · refine sSup_le ?_
      rintro a ⟨p, hp_mem, rfl⟩
      have hp_order : HasOrderAtLeast x xStar p :=
        (mem_admissibleExponents x xStar p).mp hp_mem
      have hp_lower : 1 ≤ p := ((hasOrderAtLeast_iff x xStar p).mp hp_order).2.2.1
      have hp_upper : p ≤ 1 := le_of_not_gt (fun hp_gt ↦ hno_larger p hp_gt hp_order)
      have hp_eq : p = 1 := le_antisymm hp_upper hp_lower
      -- Thus every element of the supremum set is exactly one.
      simp only [hp_eq, ENNReal.ofReal_one, le_refl]
    · apply le_sSup
      -- Exponent one itself witnesses the reverse inequality.
      exact ⟨1, (mem_admissibleExponents x xStar 1).mpr hone, ENNReal.ofReal_one⟩

/-- Q-superlinear convergence means convergence to `xStar`, eventual inequality to `xStar`, and
little-o decay of the next error relative to the current error. -/
def IsSuperlinear (x : ℕ → E) (xStar : E) : Prop :=
  Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
    (∀ᶠ k in Filter.atTop, x k ≠ xStar) ∧
      Asymptotics.IsLittleO Filter.atTop (fun k ↦ error x xStar (k + 1))
        (fun k ↦ error x xStar k)

/-- Q-superlinear convergence is characterized by convergence to `xStar`, eventual
inequality to `xStar`, and the little-o relation between adjacent errors. -/
theorem isSuperlinear_iff (x : ℕ → E) (xStar : E) :
    IsSuperlinear x xStar ↔
      Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
        (∀ᶠ k in Filter.atTop, x k ≠ xStar) ∧
          Asymptotics.IsLittleO Filter.atTop (fun k ↦ error x xStar (k + 1))
            (fun k ↦ error x xStar k) := by
  -- This is the public unfolding equation for superlinear convergence.
  rfl

/-- Q-superlinear convergence is equivalent to convergence to `xStar`, eventual
inequality to `xStar`, and the adjacent-error ratio tending to zero. -/
theorem isSuperlinear_iff_ratio (x : ℕ → E) (xStar : E) :
    IsSuperlinear x xStar ↔
      Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
        (∀ᶠ k in Filter.atTop, x k ≠ xStar) ∧
          Filter.Tendsto (fun k ↦ error x xStar (k + 1) / error x xStar k)
            Filter.atTop (𝓝 0) := by
  rw [isSuperlinear_iff]
  constructor
  · rintro ⟨hx, hne, hlittle⟩
    -- Little-o convergence gives convergence of the adjacent-error quotient.
    exact ⟨hx, hne, hlittle.tendsto_div_nhds_zero⟩
  · rintro ⟨hx, hne, hratio⟩
    refine ⟨hx, hne, (Asymptotics.isLittleO_iff_tendsto' ?_).2 hratio⟩
    -- Eventual inequality to the limit makes a zero current error impossible.
    filter_upwards [hne] with k hk
    intro hzero
    simp only [error_apply, norm_eq_zero, sub_eq_zero] at hzero
    exact (hk hzero).elim

section ScalarMultiplication

variable [NormedSpace ℝ E]

/-- Scaling a sequence and its limit by a real scalar scales every error by the
absolute value of that scalar. -/
theorem error_smul (x : ℕ → E) (xStar : E) (c : ℝ) (k : ℕ) :
    error (fun j ↦ c • x j) (c • xStar) k = |c| * error x xStar k := by
  -- Factor the common scalar from the difference and evaluate its norm.
  rw [error_apply, error_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]

/-- Multiplication by a nonzero real scalar preserves and reflects every lower
Q-order bound. -/
theorem hasOrderAtLeast_smul {x : ℕ → E} {xStar : E} {p c : ℝ} (hc : c ≠ 0) :
    HasOrderAtLeast (fun k ↦ c • x k) (c • xStar) p ↔
      HasOrderAtLeast x xStar p := by
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  have habsPow : |c| ^ p ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr hc) p).ne'
  have herrorNonneg (k : ℕ) : 0 ≤ error x xStar k := by
    rw [error_apply]
    exact norm_nonneg _
  have hnonstationary (k : ℕ) : c • x k ≠ c • xStar ↔ x k ≠ xStar :=
    not_congr (smul_right_inj hc)
  have hrpow (k : ℕ) :
      (|c| * error x xStar k) ^ p = |c| ^ p * error x xStar k ^ p := by
    -- Split the power after recording nonnegativity of both factors.
    exact Real.mul_rpow (abs_nonneg c) (herrorNonneg k)
  -- Transport convergence and eventual inequality to the limit, then cancel both fixed Big-O factors.
  simp only [HasOrderAtLeast, tendsto_const_smul_iff₀ hc, hnonstationary,
    error_smul, hrpow, Asymptotics.isBigO_const_mul_left_iff habs,
    Asymptotics.isBigO_const_mul_right_iff habsPow]

/-- Multiplication by a nonzero real scalar preserves the set of admissible
Q-order exponents. -/
theorem admissibleExponents_smul {x : ℕ → E} {xStar : E} {c : ℝ} (hc : c ≠ 0) :
    admissibleExponents (fun k ↦ c • x k) (c • xStar) =
      admissibleExponents x xStar := by
  -- Membership in the two sets agrees by scalar invariance of every lower order bound.
  ext p
  rw [mem_admissibleExponents, mem_admissibleExponents, hasOrderAtLeast_smul hc]

/-- Multiplication by a nonzero real scalar preserves the totalized Q-order. -/
theorem order_smul {x : ℕ → E} {xStar : E} {c : ℝ} (hc : c ≠ 0) :
    order (fun k ↦ c • x k) (c • xStar) = order x xStar := by
  -- Equal admissible-exponent sets have the same extended supremum.
  rw [order_def, order_def, admissibleExponents_smul hc]

end ScalarMultiplication

/-- A linear isometry preserves the
error of a sequence at every index. -/
theorem error_linearIsometry
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E →ₗᵢ[ℝ] E') (x : ℕ → E) (xStar : E) (k : ℕ) :
    QConvergence.error (fun j ↦ f (x j)) (f xStar) k =
      QConvergence.error x xStar k := by
  -- Move the difference through the linear map and use norm preservation.
  rw [QConvergence.error_apply, QConvergence.error_apply, ← map_sub, f.norm_map]

/-- A linear isometry preserves and
reflects every lower Q-order bound. -/
theorem hasOrderAtLeast_linearIsometry
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E →ₗᵢ[ℝ] E') (x : ℕ → E) (xStar : E) (p : ℝ) :
    QConvergence.HasOrderAtLeast (fun k ↦ f (x k)) (f xStar) p ↔
      QConvergence.HasOrderAtLeast x xStar p := by
  have hTendsto :
      Filter.Tendsto (fun k ↦ f (x k)) Filter.atTop (𝓝 (f xStar)) ↔
        Filter.Tendsto x Filter.atTop (𝓝 xStar) := by
    constructor
    · intro hImage
      rw [tendsto_iff_norm_sub_tendsto_zero] at hImage
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [← map_sub, f.norm_map] using hImage
    · intro hSource
      rw [tendsto_iff_norm_sub_tendsto_zero] at hSource
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [← map_sub, f.norm_map] using hSource
  have hNe (k : ℕ) : f (x k) ≠ f xStar ↔ x k ≠ xStar := by
    constructor
    · intro hImage hEq
      exact hImage (congrArg f hEq)
    · intro hSource hEq
      exact hSource (f.injective hEq)
  -- All four clauses in the quantitative characterization are unchanged.
  simp only [QConvergence.hasOrderAtLeast_iff, hTendsto, hNe,
    QConvergence.error_linearIsometry]

/-- A linear isometry preserves
Q-superlinear convergence. -/
theorem isSuperlinear_linearIsometry
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E →ₗᵢ[ℝ] E') (x : ℕ → E) (xStar : E)
    (h : QConvergence.IsSuperlinear x xStar) :
    QConvergence.IsSuperlinear (fun k ↦ f (x k)) (f xStar) := by
  rw [QConvergence.isSuperlinear_iff_ratio] at h ⊢
  rcases h with ⟨hTendsto, hNe, hRatio⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Norm preservation transfers convergence to the embedded limit.
    rw [tendsto_iff_norm_sub_tendsto_zero] at hTendsto ⊢
    simpa only [← map_sub, f.norm_map] using hTendsto
  · filter_upwards [hNe] with k hk
    intro hEq
    exact hk (f.injective hEq)
  · -- The adjacent-error quotient is literally unchanged.
    simpa only [QConvergence.error_linearIsometry] using hRatio

/-- A linear isometry preserves the
totalized Q-order. -/
theorem order_linearIsometry
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E →ₗᵢ[ℝ] E') (x : ℕ → E) (xStar : E) :
    QConvergence.order (fun k ↦ f (x k)) (f xStar) =
      QConvergence.order x xStar := by
  have hExponents :
      QConvergence.admissibleExponents (fun k ↦ f (x k)) (f xStar) =
        QConvergence.admissibleExponents x xStar := by
    ext p
    rw [QConvergence.mem_admissibleExponents, QConvergence.mem_admissibleExponents,
      QConvergence.hasOrderAtLeast_linearIsometry]
  -- Equal admissible exponent sets have equal extended suprema.
  rw [QConvergence.order_def, QConvergence.order_def, hExponents]

/-- Multiplication by a nonzero
real scalar preserves Q-superlinear convergence. -/
theorem isSuperlinear_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (xStar : E) (c : ℝ) (hc : c ≠ 0)
    (h : QConvergence.IsSuperlinear x xStar) :
    QConvergence.IsSuperlinear (fun k ↦ c • x k) (c • xStar) := by
  rw [QConvergence.isSuperlinear_iff_ratio] at h ⊢
  rcases h with ⟨hTendsto, hNe, hRatio⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (tendsto_const_smul_iff₀ hc).2 hTendsto
  · filter_upwards [hNe] with k hk
    intro hEq
    exact hk (smul_right_inj hc |>.mp hEq)
  · have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
    simpa only [QConvergence.error_smul, mul_div_mul_left _ _ habs] using hRatio

end QConvergence

section

open Filter

variable {E : Type u} [NormedAddCommGroup E]

/-- The `Q`-error ratio of order `α` for `x` relative to `xStar`.
As a raw function this uses Lean's totalized real division when the denominator vanishes; the
quotient-limit predicates below add eventual nonvanishing hypotheses where needed. -/
@[expose] noncomputable def qErrorRatio (x : ℕ → E) (xStar : E) (α : ℝ) : ℕ → ℝ :=
  fun k ↦ ‖x (k + 1) - xStar‖ / Real.rpow ‖x k - xStar‖ α

/-- The defining formula for `qErrorRatio`. -/
@[simp] theorem qErrorRatio_apply (x : ℕ → E) (xStar : E) (α : ℝ) (k : ℕ) :
    qErrorRatio x xStar α k = ‖x (k + 1) - xStar‖ / Real.rpow ‖x k - xStar‖ α := rfl

/-- Denominator-safe `Q`-ratio convergence to `xStar` requires convergence of the sequence,
eventual inequality to `xStar`, and convergence of the order-`α` error ratio to `β`. -/
structure HasQRatioConvergenceTo (x : ℕ → E) (xStar : E) (α β : ℝ) : Prop where
  /-- The sequence converges to `xStar`. -/
  tendsto : Tendsto x atTop (nhds xStar)
  /-- The quotient denominator is well-defined on a tail. -/
  eventually_ne : ∀ᶠ k in atTop, x k ≠ xStar
  /-- The `Q`-error ratio converges to `β`. -/
  ratio_tendsto : Tendsto (qErrorRatio x xStar α) atTop (nhds β)

/-- The defining characterization of `HasQRatioConvergenceTo`. -/
theorem hasQRatioConvergenceTo_iff (x : ℕ → E) (xStar : E) (α β : ℝ) :
    HasQRatioConvergenceTo x xStar α β ↔
      Tendsto x atTop (nhds xStar) ∧
        (∀ᶠ k in atTop, x k ≠ xStar) ∧
        Tendsto (qErrorRatio x xStar α) atTop (nhds β) := by
  constructor
  · intro h
    exact ⟨h.tendsto, h.eventually_ne, h.ratio_tendsto⟩
  · rintro ⟨tendsto, eventually_ne, ratio_tendsto⟩
    exact ⟨tendsto, eventually_ne, ratio_tendsto⟩

/-- A sequence `x` has `α`-order `Q`-convergence to `xStar`
with positive quotient limit `β` when `1 ≤ α`, `x` converges to `xStar`, and the ratio
`‖x (k + 1) - xStar‖ / ‖x k - xStar‖^α` tends to `β`. The eventual nonvanishing forced by the
positive limit is a derived property. -/
structure HasQOrderConvergenceTo (x : ℕ → E) (xStar : E) (α β : ℝ) : Prop where
  /-- The order parameter satisfies the lower bound for Q-order convergence. -/
  one_le : 1 ≤ α
  /-- The quotient limit is a positive constant, for positive-limit Q-order convergence. -/
  beta_pos : 0 < β
  /-- The sequence converges to `xStar`. -/
  tendsto : Tendsto x atTop (nhds xStar)
  /-- The `Q`-error ratio converges to `β`. -/
  ratio_tendsto : Tendsto (qErrorRatio x xStar α) atTop (nhds β)

/-- The defining characterization of `HasQOrderConvergenceTo`. -/
theorem hasQOrderConvergenceTo_iff (x : ℕ → E) (xStar : E) (α β : ℝ) :
    HasQOrderConvergenceTo x xStar α β ↔
      1 ≤ α ∧ 0 < β ∧ Tendsto x atTop (nhds xStar) ∧
        Tendsto (qErrorRatio x xStar α) atTop (nhds β) := by
  constructor
  · intro h
    exact ⟨h.one_le, h.beta_pos, h.tendsto, h.ratio_tendsto⟩
  · rintro ⟨one_le, beta_pos, tendsto, ratio_tendsto⟩
    exact
      { one_le := one_le
        beta_pos := beta_pos
        tendsto := tendsto
        ratio_tendsto := ratio_tendsto }

/-- Positive-limit `Q`-order convergence forces the denominator to be nonzero on a tail. -/
theorem HasQOrderConvergenceTo.eventually_ne
    {x : ℕ → E} {xStar : E} {α β : ℝ} (h : HasQOrderConvergenceTo x xStar α β) :
    ∀ᶠ k in atTop, x k ≠ xStar := by
  -- Use the positive quotient limit to force the ratio away from `0` on a tail.
  have hHalf : β / 2 < β := by linarith [h.beta_pos]
  have hαne : α ≠ 0 := by
    have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one h.one_le
    exact ne_of_gt hαpos
  filter_upwards [h.ratio_tendsto.eventually (Ioi_mem_nhds hHalf)] with k hk
  intro hxk
  -- If `x k = xStar`, then the denominator vanishes and the totalized ratio is `0`.
  have hratio_zero : qErrorRatio x xStar α k = 0 := by
    rw [qErrorRatio_apply, hxk, sub_self, norm_zero]
    rw [show Real.rpow (0 : ℝ) α = 0 by simpa using Real.zero_rpow hαne, div_zero]
  have : ¬ β / 2 < qErrorRatio x xStar α k := by
    rw [hratio_zero]
    linarith [h.beta_pos]
  exact this hk

/-- Positive-limit `Q`-order convergence gives denominator-safe ratio convergence at the same
order and quotient limit. -/
theorem HasQOrderConvergenceTo.toHasQRatioConvergenceTo
    {x : ℕ → E} {xStar : E} {α β : ℝ} (h : HasQOrderConvergenceTo x xStar α β) :
    HasQRatioConvergenceTo x xStar α β :=
  { tendsto := h.tendsto
    eventually_ne := h.eventually_ne
    ratio_tendsto := h.ratio_tendsto }

/-- Positive-limit `Q`-order convergence gives a positive constant `C` such that
`‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖^α` on a tail. -/
theorem HasQOrderConvergenceTo.hasEventualRpowErrorEstimateTo
    {x : ℕ → E} {xStar : E} {α β : ℝ}
    (h : HasQOrderConvergenceTo x xStar α β) :
    ∃ C ∈ Set.Ioi (0 : ℝ),
      ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C * Real.rpow ‖x k - xStar‖ α := by
  refine ⟨β + 1, show 0 < β + 1 by linarith [h.beta_pos], ?_⟩
  -- Bound the quotient by a fixed constant and then clear the positive denominator.
  have hUpper : β < β + 1 := by linarith
  filter_upwards
      [h.ratio_tendsto.eventually (Iio_mem_nhds hUpper), h.eventually_ne] with k hkRatio hkNe
  have hnorm_pos : 0 < ‖x k - xStar‖ := by
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hkNe)
  have hdenom_pos : 0 < Real.rpow ‖x k - xStar‖ α := Real.rpow_pos_of_pos hnorm_pos α
  have hkRatio_le : qErrorRatio x xStar α k ≤ β + 1 := hkRatio.le
  rw [qErrorRatio_apply] at hkRatio_le
  exact (div_le_iff₀ hdenom_pos).1 hkRatio_le

/-- At an index with nonzero error, an order-`α` error estimate bounds the first-order
`Q`-error ratio by `C * ‖x k - xStar‖^(α - 1)`. -/
private lemma qErrorRatio_one_le_of_rpowErrorEstimate
    {x : ℕ → E} {xStar : E} {α C : ℝ} {k : ℕ}
    (hxk : x k ≠ xStar)
    (hestimate : ‖x (k + 1) - xStar‖ ≤ C * Real.rpow ‖x k - xStar‖ α) :
    qErrorRatio x xStar 1 k ≤ C * Real.rpow ‖x k - xStar‖ (α - 1) := by
  -- Rewrite the order-`α` estimate so that dividing by the first-order denominator is exact.
  have hnorm_pos : 0 < ‖x k - xStar‖ := by
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hxk)
  have hone : Real.rpow ‖x k - xStar‖ 1 = ‖x k - xStar‖ := by
    simp
  have hrpow_split :
      Real.rpow ‖x k - xStar‖ α =
        Real.rpow ‖x k - xStar‖ (α - 1) * ‖x k - xStar‖ := by
    have hrpow_add :
        Real.rpow ‖x k - xStar‖ ((α - 1) + 1) =
          Real.rpow ‖x k - xStar‖ (α - 1) * Real.rpow ‖x k - xStar‖ 1 := by
      simpa using (Real.rpow_add hnorm_pos (α - 1) 1)
    calc
      Real.rpow ‖x k - xStar‖ α = Real.rpow ‖x k - xStar‖ ((α - 1) + 1) := by
        congr 2
        linarith
      _ = Real.rpow ‖x k - xStar‖ (α - 1) * Real.rpow ‖x k - xStar‖ 1 := hrpow_add
      _ = Real.rpow ‖x k - xStar‖ (α - 1) * ‖x k - xStar‖ := by rw [hone]
  rw [qErrorRatio_apply, hone]
  have hmul :
      ‖x (k + 1) - xStar‖ ≤
        (C * Real.rpow ‖x k - xStar‖ (α - 1)) * ‖x k - xStar‖ := by
    calc
      ‖x (k + 1) - xStar‖ ≤ C * Real.rpow ‖x k - xStar‖ α := hestimate
      _ = C * (Real.rpow ‖x k - xStar‖ (α - 1) * ‖x k - xStar‖) := by rw [hrpow_split]
      _ = (C * Real.rpow ‖x k - xStar‖ (α - 1)) * ‖x k - xStar‖ := by
            simp [mul_assoc]
  -- Divide by the positive norm to obtain the desired first-order quotient bound.
  exact (div_le_iff₀ hnorm_pos).2 hmul

/-- A sequence converges `Q`-linearly to `xStar` when it has first-order `Q`-convergence with
quotient limit `β` satisfying `β < 1`; positivity is part of `HasQOrderConvergenceTo`. -/
@[expose] def HasQLinearConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  ∃ β : ℝ, β < 1 ∧ HasQOrderConvergenceTo x xStar 1 β

/-- The defining characterization of `HasQLinearConvergenceTo`. -/
theorem hasQLinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    HasQLinearConvergenceTo x xStar ↔
      ∃ β : ℝ, β < 1 ∧ HasQOrderConvergenceTo x xStar 1 β := Iff.rfl

/-- A sequence that converges `Q`-linearly to `xStar` converges to `xStar` in the
norm topology. -/
theorem HasQLinearConvergenceTo.tendsto
    {x : ℕ → E} {xStar : E} (h : HasQLinearConvergenceTo x xStar) :
    Tendsto x atTop (nhds xStar) := by
  rcases (hasQLinearConvergenceTo_iff x xStar).mp h with ⟨_, _, hOrder⟩
  exact hOrder.tendsto

/-- A sequence converges `Q`-superlinearly to `xStar` when it converges to `xStar` and its
first-order `Q`-error ratio tends to `0`. Denominator nonvanishing, when genuinely needed for a
derived comparison, is supplied separately as an auxiliary hypothesis. -/
structure HasQSuperlinearConvergenceTo (x : ℕ → E) (xStar : E) : Prop where
  /-- The sequence converges to `xStar`. -/
  tendsto : Tendsto x atTop (nhds xStar)
  /-- The first-order `Q`-error ratio converges to `0`. -/
  ratio_tendsto : Tendsto (qErrorRatio x xStar 1) atTop (nhds 0)

/-- The defining characterization of `HasQSuperlinearConvergenceTo`. -/
theorem hasQSuperlinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    HasQSuperlinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧
        Tendsto (qErrorRatio x xStar 1) atTop (nhds 0) := by
  constructor
  · intro h
    exact ⟨h.tendsto, h.ratio_tendsto⟩
  · rintro ⟨tendsto, ratio_tendsto⟩
    exact ⟨tendsto, ratio_tendsto⟩

/-- A `Q`-superlinear sequence that eventually differs from its limit has denominator-safe
ratio convergence of order one with quotient limit zero. -/
def HasQSuperlinearConvergenceTo.toHasQRatioConvergenceTo
    {x : ℕ → E} {xStar : E} (h : HasQSuperlinearConvergenceTo x xStar)
    (eventually_ne : ∀ᶠ k in atTop, x k ≠ xStar) :
    HasQRatioConvergenceTo x xStar 1 0 :=
  { tendsto := h.tendsto
    eventually_ne := eventually_ne
    ratio_tendsto := h.ratio_tendsto }

/-- Higher-order `Q`-convergence with order `α > 1` implies `Q`-superlinear convergence. -/
def HasQOrderConvergenceTo.hasQSuperlinearConvergenceTo
    {x : ℕ → E} {xStar : E} {α β : ℝ}
    (h : HasQOrderConvergenceTo x xStar α β) (hα : 1 < α) :
    HasQSuperlinearConvergenceTo x xStar := by
  rcases h.hasEventualRpowErrorEstimateTo with ⟨C, hCpos, hEstimate⟩
  refine
    { tendsto := h.tendsto
      ratio_tendsto := ?_ }
  -- The base error norm tends to `0`, so its `(α - 1)`-power also tends to `0`.
  have hαsub_pos : 0 < α - 1 := by linarith
  have hnorm_tendsto : Tendsto (fun k ↦ ‖x k - xStar‖) atTop (nhds 0) := by
    have hsub_tendsto :
        Tendsto (fun k ↦ x k - xStar) atTop (nhds (xStar - xStar)) := by
      exact h.tendsto.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ xStar) atTop (nhds xStar))
    simpa using hsub_tendsto.norm
  have hpow_tendsto :
      Tendsto (fun k ↦ Real.rpow ‖x k - xStar‖ (α - 1)) atTop (nhds 0) := by
    exact Filter.Tendsto.rpow_const_nhds_zero hnorm_tendsto hαsub_pos
  have hmajor_tendsto :
      Tendsto (fun k ↦ C * Real.rpow ‖x k - xStar‖ (α - 1)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hpow_tendsto)
  -- Squeeze the first-order ratio between `0` and the vanishing majorant.
  have hratio_nonneg : ∀ᶠ k in atTop, 0 ≤ qErrorRatio x xStar 1 k := by
    exact Eventually.of_forall fun k ↦ by
      rw [qErrorRatio_apply]
      exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hratio_le :
      ∀ᶠ k in atTop, qErrorRatio x xStar 1 k ≤ C * Real.rpow ‖x k - xStar‖ (α - 1) := by
    filter_upwards [hEstimate, h.eventually_ne] with k hkEstimate hkNe
    exact
      qErrorRatio_one_le_of_rpowErrorEstimate
        (x := x) (xStar := xStar) (α := α) (C := C) (k := k) hkNe hkEstimate
  exact squeeze_zero' hratio_nonneg hratio_le hmajor_tendsto

/-- A sequence converges `Q`-quadratically to `xStar` when it has second-order `Q`-convergence
with a positive quotient limit. -/
@[expose] def HasQQuadraticConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  ∃ β : ℝ, HasQOrderConvergenceTo x xStar 2 β

/-- The defining characterization of `HasQQuadraticConvergenceTo`. -/
theorem hasQQuadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    HasQQuadraticConvergenceTo x xStar ↔
      ∃ β : ℝ, HasQOrderConvergenceTo x xStar 2 β := Iff.rfl

/-- A sequence that converges `Q`-quadratically to `xStar` converges to `xStar` in the
norm topology. -/
theorem HasQQuadraticConvergenceTo.tendsto
    {x : ℕ → E} {xStar : E} (h : HasQQuadraticConvergenceTo x xStar) :
    Tendsto x atTop (nhds xStar) := by
  rcases (hasQQuadraticConvergenceTo_iff x xStar).mp h with ⟨_, hOrder⟩
  exact hOrder.tendsto

/-- `Q`-quadratic convergence implies `Q`-superlinear convergence. -/
theorem hasQSuperlinearConvergenceTo_of_hasQQuadraticConvergenceTo
    {x : ℕ → E} {xStar : E}
    (h : HasQQuadraticConvergenceTo x xStar) :
    HasQSuperlinearConvergenceTo x xStar := by
  rcases h with ⟨β, hβ⟩
  exact hβ.hasQSuperlinearConvergenceTo one_lt_two

/-- Positive-limit `Q`-convergence of order `α` implies a lower `Q`-order bound at `α`. -/
theorem HasQOrderConvergenceTo.hasOrderAtLeast
    {x : ℕ → E} {xStar : E} {α β : ℝ} (h : HasQOrderConvergenceTo x xStar α β) :
    QConvergence.HasOrderAtLeast x xStar α := by
  obtain ⟨C, hC, hbound⟩ := h.hasEventualRpowErrorEstimateTo
  exact (QConvergence.hasOrderAtLeast_iff x xStar α).mpr
    ⟨h.tendsto, h.eventually_ne, h.one_le, C, hC, hbound⟩

/-- `Q`-superlinear convergence in the little-o sense is equivalent to denominator-safe
ratio convergence of order one with quotient limit zero. -/
theorem QConvergence.isSuperlinear_iff_hasQRatioConvergenceTo (x : ℕ → E) (xStar : E) :
    QConvergence.IsSuperlinear x xStar ↔ HasQRatioConvergenceTo x xStar 1 0 := by
  have hratio : qErrorRatio x xStar 1 =
      (fun k ↦ QConvergence.error x xStar (k + 1) / QConvergence.error x xStar k) := by
    funext k
    have hone : Real.rpow ‖x k - xStar‖ 1 = ‖x k - xStar‖ := Real.rpow_one _
    rw [qErrorRatio_apply, hone, QConvergence.error_apply, QConvergence.error_apply]
  rw [QConvergence.isSuperlinear_iff_ratio, hasQRatioConvergenceTo_iff, hratio]


/-- For `C > 0` and `0 < β < 1`, the sequence `C * β^(k+1)` converges `Q`-linearly
to zero with quotient limit `β`. -/
theorem HasQLinearConvergenceTo.scaledGeometric
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasQLinearConvergenceTo (fun k : ℕ ↦ C * β ^ (k + 1)) 0 := by
  refine ⟨β, hβ1, ?_⟩
  refine
    { one_le := ?_
      beta_pos := ?_
      tendsto := ?_
      ratio_tendsto := ?_ }
  · norm_num
  · exact hβ0
  · -- The geometric witness tends to zero because `β ^ n → 0`.
    have hpow : Tendsto (fun n : ℕ ↦ β ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
    simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using hpow.const_mul (C * β)
  · -- The first-order `Q`-ratio is constantly `β`.
    have hratio :
        qErrorRatio (fun k : ℕ ↦ C * β ^ (k + 1)) 0 1 = fun _ : ℕ ↦ β := by
      funext k
      have hkpow : C * β ^ (k + 1) ≠ 0 := by positivity
      calc
        qErrorRatio (fun k : ℕ ↦ C * β ^ (k + 1)) 0 1 k
            = (C * β ^ (k + 2)) / (C * β ^ (k + 1)) := by
                rw [qErrorRatio_apply]
                simp [abs_of_nonneg, hC.le, hβ0.le]
        _ = β := by
          rw [pow_succ']
          field_simp [hkpow]
    rw [hratio]
    simp

/-- For `C > 0` and `0 < β < 1`, the sequence `C * β^(2^(k+1))` converges
`Q`-quadratically to zero with quotient limit `C⁻¹`. -/
theorem HasQQuadraticConvergenceTo.scaledDyadicGeometric
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasQQuadraticConvergenceTo (fun k : ℕ ↦ C * β ^ (2 ^ (k + 1 : ℕ))) 0 := by
  refine ⟨C⁻¹, ?_⟩
  refine
    { one_le := by norm_num
      beta_pos := by positivity
      tendsto := ?_
      ratio_tendsto := ?_ }
  · -- The dyadic-geometric witness tends to zero because the exponent `2^(k+1)` diverges.
    have hpow : Tendsto (fun n : ℕ ↦ β ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
    have hexp : Tendsto (fun n : ℕ ↦ 2 ^ (n + 1 : ℕ)) atTop atTop := by
      exact
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp
          (Filter.tendsto_add_atTop_nat 1)
    simpa using (hpow.comp hexp).const_mul C
  · -- The second-order `Q`-ratio is the positive constant `C⁻¹`.
    have hratio :
        qErrorRatio (fun k : ℕ ↦ C * β ^ (2 ^ (k + 1 : ℕ))) 0 2 =
          fun _ : ℕ ↦ C⁻¹ := by
      funext k
      have hkpow : β ^ (2 ^ (k + 1 : ℕ)) ≠ 0 := by
        positivity
      calc
        qErrorRatio (fun k : ℕ ↦ C * β ^ (2 ^ (k + 1 : ℕ))) 0 2 k
            = (C * β ^ (2 ^ (k + 2 : ℕ))) /
                ((C * β ^ (2 ^ (k + 1 : ℕ))) ^ 2) := by
                  rw [qErrorRatio_apply]
                  simp [abs_of_nonneg, hC.le, hβ0.le]
        _ = C⁻¹ := by
          rw [show 2 ^ (k + 2 : ℕ) = 2 ^ (k + 1 : ℕ) * 2 by
            rw [pow_succ']
            ring]
          rw [pow_mul]
          field_simp [hC.ne', hkpow]
    rw [hratio]
    simp

end
