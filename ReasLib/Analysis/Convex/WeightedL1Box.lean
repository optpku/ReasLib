/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Order.CoordinateBox
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A sublevel set of a finite nonnegatively weighted absolute-value sum is closed. -/
theorem isClosed_weighted_l1_sublevel
    (ω : ι → NNReal) (β : ℝ) :
    IsClosed {x : (EuclideanSpace ℝ ι) | (∑ i, (ω i : ℝ) * |x i|) ≤ β} := by
  let f : (EuclideanSpace ℝ ι) → ℝ := fun x ↦ ∑ i, (ω i : ℝ) * |x i|
  -- The weighted absolute-value sum is continuous term by term.
  have hf : Continuous f := by
    unfold f
    refine continuous_finset_sum Finset.univ ?_
    intro i hi
    simpa [Real.norm_eq_abs] using
      ((PiLp.continuous_apply (2 : ENNReal) (fun _ ↦ ℝ) i).norm.const_mul
        (ω i : ℝ))
  -- Closedness follows from taking a closed sublevel set of a continuous map.
  simpa [f] using (isClosed_Iic.preimage hf)

/-- A sublevel set of a finite nonnegatively weighted absolute-value sum is convex. -/
theorem convex_weighted_l1_sublevel
    (ω : ι → NNReal) (β : ℝ) :
    Convex ℝ {x : (EuclideanSpace ℝ ι) | (∑ i, (ω i : ℝ) * |x i|) ≤ β} := by
  intro x hx y hy a b ha hb hab
  change (∑ i, (ω i : ℝ) * |(a • x + b • y) i|) ≤ β
  have hxβ : (∑ i, (ω i : ℝ) * |x i|) ≤ β := by
    simpa using hx
  have hyβ : (∑ i, (ω i : ℝ) * |y i|) ≤ β := by
    simpa using hy
  -- Bound each coordinate of the convex combination by the triangle inequality.
  have hterm :
      ∀ i,
        (ω i : ℝ) * |(a • x + b • y) i| ≤
          (ω i : ℝ) * (a * |x i| + b * |y i|) := by
    intro i
    have habs :
        |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
      calc
        |(a • x + b • y) i| = |a * x i + b * y i| := by
          simp [smul_eq_mul]
        _ ≤ |a * x i| + |b * y i| := by
          simpa [Real.norm_eq_abs] using norm_add_le (a * x i) (b * y i)
        _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
    have hω : 0 ≤ (ω i : ℝ) := by
      exact_mod_cast (ω i).2
    exact mul_le_mul_of_nonneg_left habs hω
  have hsum :
      (∑ i, (ω i : ℝ) * |(a • x + b • y) i|) ≤
        ∑ i, (ω i : ℝ) * (a * |x i| + b * |y i|) := by
    exact Finset.sum_le_sum fun i hi ↦ hterm i
  -- Rearrange the bound into the convex combination of the endpoint sums.
  calc
    (∑ i, (ω i : ℝ) * |(a • x + b • y) i|) ≤
        ∑ i, (ω i : ℝ) * (a * |x i| + b * |y i|) := hsum
    _ = a * ∑ i, (ω i : ℝ) * |x i| + b * ∑ i, (ω i : ℝ) * |y i| := by
      calc
        (∑ i, (ω i : ℝ) * (a * |x i| + b * |y i|)) =
            ∑ i, (a * ((ω i : ℝ) * |x i|) + b * ((ω i : ℝ) * |y i|)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
        _ = a * ∑ i, (ω i : ℝ) * |x i| + b * ∑ i, (ω i : ℝ) * |y i| := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_add_distrib]
    _ ≤ a * β + b * β := by
      gcongr
    _ = (a + b) * β := by
      ring
    _ = β := by
      rw [hab, one_mul]

/-- The intersection of a nonnegatively weighted absolute-value sublevel with a symmetric
coordinate box whose half-widths may be infinite. -/
def weighted_l1_box_constraint_set
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x |
    (∑ i, (ω i : ℝ) * |x i|) ≤ β ∧
      x ∈
        ((WithLp.equiv (2 : ENNReal) (ι → ℝ)) ⁻¹' Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set (EuclideanSpace ℝ ι))}

/-- A point lies in the weighted `ℓ¹` box-constrained set exactly when its weighted `ℓ¹` value is
at most `β` and every coordinate satisfies `|x i| ≤ α i`, with `α i = ∞` allowed. -/
theorem mem_weighted_l1_box_constraint_set_iff
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) (x : (EuclideanSpace ℝ ι)) :
    x ∈ weighted_l1_box_constraint_set ω α β ↔
      (∑ i, (ω i : ℝ) * |x i|) ≤ β ∧ ∀ i, ENNReal.ofReal |x i| ≤ α i := by
  constructor
  · rintro ⟨hβ, hx⟩
    exact ⟨hβ, (mem_symmetricBox_iff α x).1 hx⟩
  · rintro ⟨hβ, hx⟩
    exact ⟨hβ, (mem_symmetricBox_iff α x).2 hx⟩

-- Proof sketch: the zero vector has weighted `ℓ¹` value `0`, so `0 ≤ β` implies the sublevel
-- inequality, and the coordinate box constraints hold trivially because `|0| = 0`.
/-- The weighted `ℓ¹` box-constrained set is nonempty whenever `β ≥ 0`. -/
theorem weighted_l1_box_constraint_set_nonempty_of_nonneg
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) (hβ : 0 ≤ β) :
    (weighted_l1_box_constraint_set ω α β).Nonempty := by
  -- Use the zero vector, whose weighted `ℓ¹` value is zero and which satisfies the box bounds.
  refine ⟨0, ?_⟩
  rw [mem_weighted_l1_box_constraint_set_iff]
  constructor
  · simpa using hβ
  · intro i
    simp

-- Proof sketch: the weighted `ℓ¹` inequality is a closed sublevel condition for a continuous
-- finite sum of absolute values, and the coordinate box constraints are closed; their
-- intersection is therefore closed.
/-- The weighted `ℓ¹` box-constrained set is closed. -/
theorem weighted_l1_box_constraint_set_isClosed
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) :
    IsClosed (weighted_l1_box_constraint_set ω α β) := by
  have hset :
      weighted_l1_box_constraint_set ω α β =
        {x : (EuclideanSpace ℝ ι) | (∑ i, (ω i : ℝ) * |x i|) ≤ β} ∩
          {x : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |x i| ≤ α i} := by
    -- Rewrite the set as the intersection of the weighted sublevel and the box.
    ext x
    simp [mem_weighted_l1_box_constraint_set_iff]
  -- Closedness follows from the two closed factors.
  rw [hset]
  exact
    (isClosed_weighted_l1_sublevel ω β).inter
      (isClosed_symmetric_abs_box α)

-- Proof sketch: the weighted `ℓ¹` sublevel set is convex, the symmetric coordinate box is convex,
-- and `weighted_l1_box_constraint_set ω α β` is their intersection.
/-- The weighted `ℓ¹` box-constrained set is convex. -/
theorem weighted_l1_box_constraint_set_convex
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) :
    Convex ℝ (weighted_l1_box_constraint_set ω α β) := by
  have hset :
      weighted_l1_box_constraint_set ω α β =
        {x : (EuclideanSpace ℝ ι) | (∑ i, (ω i : ℝ) * |x i|) ≤ β} ∩
          {x : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |x i| ≤ α i} := by
    -- Rewrite the set as the intersection of the weighted sublevel and the box.
    ext x
    simp [mem_weighted_l1_box_constraint_set_iff]
  -- Convexity follows from the two convex factors.
  rw [hset]
  exact
    (convex_weighted_l1_sublevel ω β).inter
      (convex_symmetric_abs_box α)

/-- The extended-real-valued penalty
`x ↦ ωᵀ|x| + δ_{Box(-α, α)}(x)` attached to the weighted box constraint. -/
def weighted_l1_box_penalty
    (ω : ι → NNReal) (α : ι → ENNReal) : (EuclideanSpace ℝ ι) → EReal :=
  fun x ↦
    ((∑ i, (ω i : ℝ) * |x i| : ℝ) : EReal) +
      extendedIndicator
        (((WithLp.equiv (2 : ENNReal) (ι → ℝ)) ⁻¹' Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set (EuclideanSpace ℝ ι))) x

-- Proof sketch: unfold `weighted_l1_box_penalty`; the value is by definition the finite weighted
-- absolute-value sum, viewed in `EReal`, plus the indicator of the symmetric box.
/-- Evaluating `weighted_l1_box_penalty` gives the weighted absolute-value sum plus the indicator
of the symmetric box. -/
theorem weighted_l1_box_penalty_apply
    (ω : ι → NNReal) (α : ι → ENNReal) (x : (EuclideanSpace ℝ ι)) :
    weighted_l1_box_penalty ω α x =
      ((∑ i, (ω i : ℝ) * |x i| : ℝ) : EReal) +
        extendedIndicator {y : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |y i| ≤ α i} x := by
  have hbox :
      ((WithLp.equiv (2 : ENNReal) (ι → ℝ)) ⁻¹' Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set (EuclideanSpace ℝ ι)) =
        {y : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |y i| ≤ α i} := by
    ext y
    exact mem_symmetricBox_iff α y
  simp [weighted_l1_box_penalty, hbox]

-- Proof sketch: extensionality on `x`; unfold `weighted_l1_box_constraint_set`,
-- `weighted_l1_box_penalty`, `symmetricBox`, and `extendedIndicator`. On the box, the indicator
-- term is `0`, so the sublevel condition reduces to `∑ i, ω_i |x_i| ≤ β`; outside the box, the
-- indicator term is `⊤`, so the sublevel condition fails.
/-- The weighted box-constrained set is the `β`-sublevel set of the penalty
`x ↦ ωᵀ|x| + δ_{Box(-α, α)}(x)`. -/
theorem weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) :
    weighted_l1_box_constraint_set ω α β =
      (weighted_l1_box_penalty ω α) ⁻¹' Set.Iic (β : EReal) := by
  have hbox :
      ((WithLp.equiv (2 : ENNReal) (ι → ℝ)) ⁻¹' Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set (EuclideanSpace ℝ ι)) =
        {y : (EuclideanSpace ℝ ι) | ∀ i, ENNReal.ofReal |y i| ≤ α i} := by
    ext y
    exact mem_symmetricBox_iff α y
  ext x
  by_cases hx : ∀ i, ENNReal.ofReal |x i| ≤ α i
  · simp [weighted_l1_box_constraint_set, weighted_l1_box_penalty, extendedIndicator, hbox, hx,
      EReal.coe_le_coe_iff]
  · simp [weighted_l1_box_constraint_set, weighted_l1_box_penalty, extendedIndicator, hbox, hx,
      EReal.add_top_of_ne_bot, EReal.coe_ne_bot]

end

end
