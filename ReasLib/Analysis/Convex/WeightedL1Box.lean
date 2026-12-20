/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Order.CoordinateBox
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Function
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Weighted ℓ¹ constraints with coordinate bounds

The intersection of a nonnegatively weighted ℓ¹ sublevel set with a
symmetric coordinate box is closed and convex and contains the origin
when the threshold is nonnegative. It is the corresponding sublevel set
of a penalty formed by adding the extended-real indicator of the box to
the weighted absolute-value sum. The penalty is proper, lower
semicontinuous, and convex, with the box as its effective domain.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
-/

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
    refine continuous_finsetSum Finset.univ ?_
    intro i hi
    simpa [Real.norm_eq_abs] using
      ((PiLp.continuous_apply (2 : ENNReal) (fun _ ↦ ℝ) i).norm.const_mul
        (ω i : ℝ))
  -- Closedness follows from taking a closed sublevel set of a continuous map.
  simpa [f] using! (isClosed_Iic.preimage hf)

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


@[expose] public section

variable {ι : Type*} [Fintype ι]

lemma mem_effective_domain_weighted_l1_box_penalty_iff
    (ω : ι → NNReal) (α : ι → ENNReal) (y : EuclideanSpace ℝ ι) :
    y ∈ effective_domain (weighted_l1_box_penalty ω α) ↔
      ∀ i, ENNReal.ofReal |y i| ≤ α i := by
  -- The weighted absolute-value sum is always finite; only the indicator term governs finiteness.
  rw [mem_effective_domain, weighted_l1_box_penalty_apply]
  by_cases hy : ∀ i, ENNReal.ofReal |y i| ≤ α i
  · simp [extendedIndicator, hy]
  · simp [extendedIndicator, hy, EReal.add_top_of_ne_bot, EReal.coe_ne_bot]

/-- on its effective domain, the weighted box penalty reduces to the
finite weighted absolute-value sum. -/
lemma weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain
    (ω : ι → NNReal) (α : ι → ENNReal) {y : EuclideanSpace ℝ ι}
    (hy : y ∈ effective_domain (weighted_l1_box_penalty ω α)) :
    weighted_l1_box_penalty ω α y =
      ((∑ i, (ω i : ℝ) * |y i| : ℝ) : EReal) := by
  -- Once `y` is known to stay in the box, the indicator term vanishes.
  have hy_box : ∀ i, ENNReal.ofReal |y i| ≤ α i :=
    (mem_effective_domain_weighted_l1_box_penalty_iff ω α y).1 hy
  rw [weighted_l1_box_penalty_apply]
  simp [extendedIndicator, hy_box]

namespace WeightedL1Box

/-- at zero weights, the weighted box penalty is just the indicator of
the effective domain of `weighted_l1_box_penalty ω α`, i.e. of the symmetric box. -/
lemma zero_weights_eq_indicator_effective_domain
    (ω : ι → NNReal) (α : ι → ENNReal) :
    weighted_l1_box_penalty (fun _ ↦ (0 : NNReal)) α =
      extendedIndicator (effective_domain (weighted_l1_box_penalty ω α)) := by
  funext y
  -- The zero-weight penalty keeps only the box indicator, and the effective domain does not
  -- depend on the weights.
  by_cases hy : ∀ i, ENNReal.ofReal |y i| ≤ α i
  · rw [weighted_l1_box_penalty_apply]
    have hy_eff : y ∈ effective_domain (weighted_l1_box_penalty ω α) := by
      exact (mem_effective_domain_weighted_l1_box_penalty_iff ω α y).2 hy
    simp [extendedIndicator, hy, hy_eff]
  · rw [weighted_l1_box_penalty_apply]
    have hy_not_eff : y ∉ effective_domain (weighted_l1_box_penalty ω α) := by
      simpa [mem_effective_domain_weighted_l1_box_penalty_iff (ω := ω) (α := α) (y := y)] using hy
    simp [extendedIndicator, hy, hy_not_eff, EReal.add_top_of_ne_bot, EReal.coe_ne_bot]

end WeightedL1Box

/-- the weighted box penalty is proper, lower semicontinuous, and
convex, so it fits the generic level-set projection framework from Theorem 6.30. -/
lemma weighted_l1_box_penalty_proper_closed_convex
    (ω : ι → NNReal) (α : ι → ENNReal) :
    IsProperExtendedRealFunction (weighted_l1_box_penalty ω α) ∧
      LowerSemicontinuous (weighted_l1_box_penalty ω α) ∧
      is_convex_function (weighted_l1_box_penalty ω α) := by
  let g : EuclideanSpace ℝ ι → ℝ := fun y ↦ ∑ i, (ω i : ℝ) * |y i|
  let B : Set (EuclideanSpace ℝ ι) := {y : EuclideanSpace ℝ ι | ∀ i, ENNReal.ofReal |y i| ≤ α i}
  have hbox_closed : IsClosed B := by
    have hset :
        weighted_l1_box_constraint_set (fun _ ↦ (0 : NNReal)) α 0 = B := by
      ext y
      simp [B, mem_weighted_l1_box_constraint_set_iff]
    simpa [hset] using
      weighted_l1_box_constraint_set_isClosed (fun _ ↦ (0 : NNReal)) α 0
  have hbox_convex : Convex ℝ B := by
    have hset :
        weighted_l1_box_constraint_set (fun _ ↦ (0 : NNReal)) α 0 = B := by
      ext y
      simp [B, mem_weighted_l1_box_constraint_set_iff]
    simpa [hset] using
      weighted_l1_box_constraint_set_convex (fun _ ↦ (0 : NNReal)) α 0
  have hcont_g : Continuous g := by
    -- The weighted absolute-value sum is continuous coordinatewise.
    unfold g
    refine continuous_finsetSum Finset.univ ?_
    intro i hi
    simpa [Real.norm_eq_abs] using
      ((PiLp.continuous_apply (2 : ENNReal) (fun _ ↦ ℝ) i).norm.const_mul (ω i : ℝ))
  have hg_closed : LowerSemicontinuous (fun y ↦ (g y : EReal)) :=
    (continuous_coe_real_ereal.comp hcont_g).lowerSemicontinuous
  have hind_closed : LowerSemicontinuous (extendedIndicator B) := by
    rw [extendedIndicator_lowerSemicontinuous_iff_isClosed]
    exact hbox_closed
  have hproper : IsProperExtendedRealFunction (weighted_l1_box_penalty ω α) := by
    refine ⟨?_, ?_⟩
    · intro y
      by_cases hy : ∀ i, ENNReal.ofReal |y i| ≤ α i
      · rw [weighted_l1_box_penalty_apply]
        simp [extendedIndicator, hy]
      · rw [weighted_l1_box_penalty_apply]
        simp [extendedIndicator, hy, EReal.add_top_of_ne_bot, EReal.coe_ne_bot]
    · refine ⟨0, ?_⟩
      have hzero : ∀ i, ENNReal.ofReal |(0 : EuclideanSpace ℝ ι) i| ≤ α i := by
        intro i
        simp
      rw [mem_effective_domain_weighted_l1_box_penalty_iff (ω := ω) (α := α) (y := (0 : EuclideanSpace ℝ ι))]
      exact hzero
  have heff :
      effective_domain (weighted_l1_box_penalty ω α) = B := by
    ext y
    simp [B, mem_effective_domain_weighted_l1_box_penalty_iff (ω := ω) (α := α) (y := y)]
  have hsum_convex : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, ?_⟩
    intro y hy z hz a b ha hb hab
    -- Convexity follows from the triangle inequality coordinatewise and nonnegative weights.
    change (∑ i, (ω i : ℝ) * |(a • y + b • z) i|) ≤
      a * (∑ i, (ω i : ℝ) * |y i|) + b * (∑ i, (ω i : ℝ) * |z i|)
    have hterm :
        ∀ i,
          (ω i : ℝ) * |(a • y + b • z) i| ≤
            (ω i : ℝ) * (a * |y i| + b * |z i|) := by
      intro i
      have habs :
          |(a • y + b • z) i| ≤ a * |y i| + b * |z i| := by
        calc
          |(a • y + b • z) i| = |a * y i + b * z i| := by
            simp [smul_eq_mul]
          _ ≤ |a * y i| + |b * z i| := by
            simpa [Real.norm_eq_abs] using norm_add_le (a * y i) (b * z i)
          _ = a * |y i| + b * |z i| := by
            rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
      have hω : 0 ≤ (ω i : ℝ) := by
        exact_mod_cast (ω i).2
      exact mul_le_mul_of_nonneg_left habs hω
    have hsum :
        (∑ i, (ω i : ℝ) * |(a • y + b • z) i|) ≤
          ∑ i, (ω i : ℝ) * (a * |y i| + b * |z i|) := by
      exact Finset.sum_le_sum fun i hi ↦ hterm i
    calc
      (∑ i, (ω i : ℝ) * |(a • y + b • z) i|) ≤
          ∑ i, (ω i : ℝ) * (a * |y i| + b * |z i|) := hsum
      _ = a * ∑ i, (ω i : ℝ) * |y i| + b * ∑ i, (ω i : ℝ) * |z i| := by
        calc
          (∑ i, (ω i : ℝ) * (a * |y i| + b * |z i|)) =
              ∑ i, (a * ((ω i : ℝ) * |y i|) + b * ((ω i : ℝ) * |z i|)) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                ring
          _ = a * ∑ i, (ω i : ℝ) * |y i| + b * ∑ i, (ω i : ℝ) * |z i| := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_add_distrib]
  have hconv_box :
      ConvexOn ℝ B (fun y ↦ (weighted_l1_box_penalty ω α y).toReal) := by
    refine ⟨hbox_convex, ?_⟩
    intro y hy z hz a b ha hb hab
    have hy_eff : y ∈ effective_domain (weighted_l1_box_penalty ω α) := by
      simpa [heff] using hy
    have hz_eff : z ∈ effective_domain (weighted_l1_box_penalty ω α) := by
      simpa [heff] using hz
    have hcombo : a • y + b • z ∈ B := hbox_convex hy hz ha hb hab
    have hcombo_eff : a • y + b • z ∈ effective_domain (weighted_l1_box_penalty ω α) := by
      simpa [heff] using hcombo
    -- After restricting to the effective domain, only the finite weighted sum remains.
    simpa [g,
        weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain (ω := ω) (α := α)
          hy_eff,
        weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain (ω := ω) (α := α)
          hz_eff,
        weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain (ω := ω) (α := α)
          hcombo_eff] using
      hsum_convex.2 (by simp) (by simp) ha hb hab
  have hconv : is_convex_function (weighted_l1_box_penalty ω α) := by
    have hne_bot :
        ∀ y ∈ effective_domain (weighted_l1_box_penalty ω α),
          weighted_l1_box_penalty ω α y ≠ ⊥ := by
      intro y hy
      rw [weighted_l1_box_penalty_eq_weighted_sum_of_mem_effective_domain (ω := ω) (α := α) hy]
      exact EReal.coe_ne_bot _
    refine (is_convex_function_iff_convexOn_toReal hne_bot).2 ?_
    simpa [heff] using hconv_box
  have hclosed : LowerSemicontinuous (weighted_l1_box_penalty ω α) := by
    -- Lower semicontinuity comes from adding the continuous weighted sum and the closed-box
    -- indicator.
    have hrepr :
        weighted_l1_box_penalty ω α = fun y ↦ (g y : EReal) + extendedIndicator B y := by
      funext y
      rw [weighted_l1_box_penalty_apply]
    rw [hrepr]
    refine hg_closed.add' hind_closed ?_
    intro y
    exact EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  exact ⟨hproper, hclosed, hconv⟩

end
