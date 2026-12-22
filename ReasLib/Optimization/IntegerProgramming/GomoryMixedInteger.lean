/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.LinearProgramming.StandardForm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gomory mixed-integer cuts

An aggregated equation with a fractional right-hand side yields a normalized
Gomory mixed-integer inequality. The coefficient formula uses fractional
parts on integer coordinates and signed ratios on continuous coordinates.
The associated split uses floor or ceiling rounding on integer coordinates
and has threshold equal to the floor of the right-hand side.

The cut is valid at nonnegative mixed-integer points satisfying the row,
including rows aggregated from a standard-form system. In the prefix
formulation the coefficients are expressed using scalar Gomory functions
for the two kinds of coordinates.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapters 5 and 6.
-/

open scoped BigOperators Matrix

public section

noncomputable section

variable {n : ℕ}

/-- The coefficient of the Gomory mixed integer cut for the aggregated equation `α x = β`
with `0 < Int.fract β`. The integer-variable indices are `I`, and indices outside `I`
are treated as continuous. -/
@[expose] def gomory_mixed_integer_inequality_coefficient
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hβ : 0 < Int.fract β)
    (j : Fin n) : ℝ :=
  let f :=
    if hfract : Int.fract β = 0 then
      False.elim ((ne_of_gt hβ) hfract)
    else
      Int.fract β
  if j ∈ I then
    if Int.fract (α j) ≤ f then
      Int.fract (α j) / f
    else
      (1 - Int.fract (α j)) / (1 - f)
  else if 0 ≤ α j then
    α j / f
  else
    (-α j) / (1 - f)

/-- The defining case split for `gomory_mixed_integer_inequality_coefficient`. -/
@[simp]
theorem gomory_mixed_integer_inequality_coefficient_eq
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hβ : 0 < Int.fract β)
    (j : Fin n) :
    gomory_mixed_integer_inequality_coefficient I α β hβ j =
      if j ∈ I then
        if Int.fract (α j) ≤ Int.fract β then
          Int.fract (α j) / Int.fract β
        else
          (1 - Int.fract (α j)) / (1 - Int.fract β)
      else if 0 ≤ α j then
        α j / Int.fract β
      else
        (-α j) / (1 - Int.fract β) :=
  by simp [gomory_mixed_integer_inequality_coefficient, ne_of_gt hβ]

/-- A real right-hand side with positive fractional part is outside the range of the integer cast. -/
theorem gomory_mixed_integer_rhs_not_integral
    (β : ℝ)
    (hβ : 0 < Int.fract β) :
    β ∉ Set.range (Int.cast : ℤ → ℝ) := by
  exact (Int.fract_ne_zero_iff).1 (ne_of_gt hβ)

/-- The Gomory mixed integer halfspace for the aggregated equation `α x = β` with
`0 < Int.fract β` and integer-variable indices `I`. Its right-hand side is `1`, and its
coefficients use `f = β - ⌊β⌋`, the fractional parts of `α j` on `I`, and the signs of
`α j` on continuous-variable indices. -/
@[expose] def gomory_mixed_integer_inequality
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hβ : 0 < Int.fract β) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    1 ≤ ∑ j : Fin n, gomory_mixed_integer_inequality_coefficient I α β hβ j * x j}

/-- A vector belongs to the Gomory mixed integer halfspace exactly when the sum of its
coordinates weighted by the mixed integer cut coefficients is at least `1`. -/
@[simp]
theorem mem_gomory_mixed_integer_inequality_iff
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hβ : 0 < Int.fract β)
    (x : Fin n → ℝ) :
    x ∈ gomory_mixed_integer_inequality I α β hβ ↔
      1 ≤ ∑ j : Fin n, gomory_mixed_integer_inequality_coefficient I α β hβ j * x j :=
  Iff.rfl

/-- The split right-hand side `π₀` associated with the Gomory mixed integer cut for
`α x = β` is the floor of `β`. -/
@[expose] def gomory_mixed_integer_split_rhs
    (β : ℝ) : ℤ :=
  Int.floor β

/-- `gomory_mixed_integer_split_rhs β` is the floor of the aggregated right-hand side `β`. -/
@[simp]
theorem gomory_mixed_integer_split_rhs_eq_floor
    (β : ℝ) :
    gomory_mixed_integer_split_rhs β = Int.floor β :=
  rfl

/-- The Gomory split right-hand side and the fractional part of `β` sum to `β`. -/
theorem gomory_mixed_integer_split_rhs_add_fract
    (β : ℝ) :
    (gomory_mixed_integer_split_rhs β : ℝ) + Int.fract β = β := by
  rw [gomory_mixed_integer_split_rhs]
  exact Int.floor_add_fract β

/-- The integer split vector `π` associated with the Gomory mixed integer cut for `α x = β`.
For `j ∈ I` it rounds `α j` down if `Int.fract (α j) ≤ Int.fract β` and up otherwise.
For continuous-variable indices it is zero. -/
@[expose] def gomory_mixed_integer_split_vector
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ) : Fin n → ℤ :=
  fun j ↦
    if j ∈ I then
      if Int.fract (α j) ≤ Int.fract β then
        Int.floor (α j)
      else
        Int.ceil (α j)
    else
      0

/-- The Gomory split vector vanishes on every continuous-variable index. -/
@[simp]
theorem gomory_mixed_integer_split_vector_eq_zero_of_not_mem
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    {j : Fin n}
    (hj : j ∉ I) :
    gomory_mixed_integer_split_vector I α β j = 0 := by
  simp [gomory_mixed_integer_split_vector, hj]

/-- On an integer-variable index with `Int.fract (α j) ≤ Int.fract β`, the Gomory split
vector uses `⌊α j⌋`. -/
@[simp] theorem gomory_mixed_integer_split_vector_eq_floor_of_mem
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    {j : Fin n}
    (hj : j ∈ I)
    (hfract : Int.fract (α j) ≤ Int.fract β) :
    gomory_mixed_integer_split_vector I α β j = Int.floor (α j) := by
  simp [gomory_mixed_integer_split_vector, hj, hfract]

/-- On an integer-variable index with `Int.fract β < Int.fract (α j)`, the Gomory split
vector uses `⌈α j⌉`. -/
@[simp] theorem gomory_mixed_integer_split_vector_eq_ceil_of_mem
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    {j : Fin n}
    (hj : j ∈ I)
    (hfract : ¬ Int.fract (α j) ≤ Int.fract β) :
    gomory_mixed_integer_split_vector I α β j = Int.ceil (α j) := by
  simp [gomory_mixed_integer_split_vector, hj, hfract]

/-- The Gomory split for `α x = β` has normal `π` supported on `I` and threshold `π₀`.
It is defined whenever the rounded normal `π` is nonzero. -/
@[expose] def gomory_mixed_integer_split
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hπ : gomory_mixed_integer_split_vector I α β ≠ 0) : Split I where
  π := gomory_mixed_integer_split_vector I α β
  π0 := gomory_mixed_integer_split_rhs β
  nonzero := hπ
  zero_on_continuous := by
    intro j hj
    exact gomory_mixed_integer_split_vector_eq_zero_of_not_mem I α β (Finset.mem_compl.mp hj)

/-- The normal of the Gomory split evaluates at `j` to the rounded split coefficient at `j`. -/
@[simp] theorem gomory_mixed_integer_split_apply
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hπ : gomory_mixed_integer_split_vector I α β ≠ 0)
    (j : Fin n) :
    (gomory_mixed_integer_split I α β hπ).π j = gomory_mixed_integer_split_vector I α β j :=
  rfl

/-- The threshold of the Gomory split is its computed split right-hand side `π₀`. -/
@[simp] theorem gomory_mixed_integer_split_pi0
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hπ : gomory_mixed_integer_split_vector I α β ≠ 0) :
    (gomory_mixed_integer_split I α β hπ).π0 = gomory_mixed_integer_split_rhs β :=
  rfl

/-- The scalar product of the rounded integer split vector with `x` is the sum of its
coefficients, cast to reals and multiplied by the corresponding coordinates of `x`. -/
theorem gomory_mixed_integer_split_vector_split_dot_eq_sum
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (x : Fin n → ℝ) :
    Int.realDotProduct (gomory_mixed_integer_split_vector I α β) x =
      ∑ j : Fin n, (gomory_mixed_integer_split_vector I α β j : ℝ) * x j := by
  simpa using Int.realDotProduct_eq_sum (gomory_mixed_integer_split_vector I α β) x

namespace ReasLib.Optimization.IntegerProgramming

/-- The Gomory split vector of the aggregated row has integral dot product with every
point whose coordinates in `I` are integral, including when the split vector is zero. -/
lemma gomorySplitVector_dot_integral
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (x : Fin n → ℝ)
    (hx_int : ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)) :
    ∃ z : ℤ,
      ∑ j : Fin n, (gomory_mixed_integer_split_vector I α β j : ℝ) * x j = (z : ℝ) := by
  classical
  by_cases hzero : gomory_mixed_integer_split_vector I α β = 0
  · -- If the split vector vanishes identically, its dot product is the integer `0`.
    refine ⟨0, by simp [hzero]⟩
  · let s : Split I := gomory_mixed_integer_split I α β hzero
    -- Otherwise we can use the existing split-integrality theorem for the supported split.
    obtain ⟨z, hz⟩ := split_dot_integral_of_integral_coordinates I s hx_int
    refine ⟨z, ?_⟩
    change Int.realDotProduct (gomory_mixed_integer_split_vector I α β) x = (z : ℝ) at hz
    simpa only [gomory_mixed_integer_split_vector_split_dot_eq_sum] using hz

/-- For a right-hand side with positive fractional part, each Gomory mixed integer cut
coefficient is the maximum of the two normalized residual gauges attached to the split vector. -/
lemma gomoryMixedIntegerCoeff_eq_max
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hβ : 0 < Int.fract β)
    (j : Fin n) :
    gomory_mixed_integer_inequality_coefficient I α β hβ j =
      max ((α j - gomory_mixed_integer_split_vector I α β j) / Int.fract β)
        (-(α j - gomory_mixed_integer_split_vector I α β j) / (1 - Int.fract β)) := by
  by_cases hj : j ∈ I
  · -- On integer-variable coordinates, the residual is either the fractional part or its
    -- negative complement according to the defining MIR case split.
    rw [gomory_mixed_integer_inequality_coefficient_eq I α β hβ j, ite_eq_left hj]
    by_cases hfract : Int.fract (α j) ≤ Int.fract β
    · rw [ite_eq_left hfract]
      have hresidual :
          α j - gomory_mixed_integer_split_vector I α β j = Int.fract (α j) := by
        rw [gomory_mixed_integer_split_vector_eq_floor_of_mem I α β hj hfract]
        linarith [Int.floor_add_fract (α j)]
      rw [hresidual]
      have hleft_nonneg : 0 ≤ Int.fract (α j) / Int.fract β := by
        exact div_nonneg (Int.fract_nonneg _) hβ.le
      have hright_nonpos : -(Int.fract (α j)) / (1 - Int.fract β) ≤ 0 := by
        have hden_nonneg : 0 ≤ 1 - Int.fract β := sub_nonneg.mpr (Int.fract_lt_one β).le
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.fract_nonneg _))
          hden_nonneg
      exact (max_eq_left (le_trans hright_nonpos hleft_nonneg)).symm
    · rw [ite_eq_right hfract]
      have hfract_ne : Int.fract (α j) ≠ 0 := by
        intro hzero
        have : Int.fract (α j) ≤ Int.fract β := by
          exact hzero ▸ Int.fract_nonneg β
        exact hfract this
      have hresidual :
          α j - gomory_mixed_integer_split_vector I α β j = -(1 - Int.fract (α j)) := by
        rw [gomory_mixed_integer_split_vector_eq_ceil_of_mem I α β hj hfract]
        have hceil :
            ((⌈α j⌉ : ℤ) : ℝ) - α j = 1 - Int.fract (α j) := by
          simpa using Int.ceil_sub_self_eq (a := α j) hfract_ne
        linarith
      rw [hresidual, neg_neg]
      have hleft_nonpos : -(1 - Int.fract (α j)) / Int.fract β ≤ 0 := by
        have hnum_nonpos : -(1 - Int.fract (α j)) ≤ 0 := by
          have hnum_nonneg : 0 ≤ 1 - Int.fract (α j) := by
            exact sub_nonneg.mpr (Int.fract_lt_one (α j)).le
          exact neg_nonpos.mpr hnum_nonneg
        exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos hβ.le
      have hright_nonneg : 0 ≤ (1 - Int.fract (α j)) / (1 - Int.fract β) := by
        have hnum_nonneg : 0 ≤ 1 - Int.fract (α j) := by
          exact sub_nonneg.mpr (Int.fract_lt_one (α j)).le
        have hden_nonneg : 0 ≤ 1 - Int.fract β := by
          exact sub_nonneg.mpr (Int.fract_lt_one β).le
        exact div_nonneg hnum_nonneg hden_nonneg
      exact (max_eq_right (le_trans hleft_nonpos hright_nonneg)).symm
  · -- On continuous-variable coordinates, the split vector vanishes and the coefficient only
    -- depends on the sign of the aggregated row entry.
    rw [gomory_mixed_integer_inequality_coefficient_eq I α β hβ j, ite_eq_right hj]
    have hsplit_zero : gomory_mixed_integer_split_vector I α β j = 0 :=
      gomory_mixed_integer_split_vector_eq_zero_of_not_mem I α β hj
    rw [hsplit_zero]
    by_cases hα : 0 ≤ α j
    · rw [ite_eq_left hα]
      have hleft_nonneg : 0 ≤ α j / Int.fract β := by
        exact div_nonneg hα hβ.le
      have hright_nonpos : -α j / (1 - Int.fract β) ≤ 0 := by
        have hden_nonneg : 0 ≤ 1 - Int.fract β := by
          exact sub_nonneg.mpr (Int.fract_lt_one β).le
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hden_nonneg
      simpa using (max_eq_left (le_trans hright_nonpos hleft_nonneg)).symm
    · rw [ite_eq_right hα]
      have hα_nonpos : α j ≤ 0 := le_of_not_ge hα
      have hleft_nonpos : α j / Int.fract β ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg hα_nonpos hβ.le
      have hright_nonneg : 0 ≤ -α j / (1 - Int.fract β) := by
        have hden_nonneg : 0 ≤ 1 - Int.fract β := by
          exact sub_nonneg.mpr (Int.fract_lt_one β).le
        exact div_nonneg (neg_nonneg.mpr hα_nonpos) hden_nonneg
      simpa using (max_eq_right (le_trans hleft_nonpos hright_nonneg)).symm

/-- If `0 < f < 1`, then for every integer shift `k` at least one of the two normalized
residual gauges of `k + f` is at least `1`. -/
lemma one_le_max_of_integer_shift
    (f : ℝ)
    (hf_pos : 0 < f)
    (hf_lt : f < 1)
    (k : ℤ) :
    1 ≤ max (((k : ℝ) + f) / f) (-((k : ℝ) + f) / (1 - f)) := by
  by_cases hk : 0 ≤ k
  · -- Nonnegative integer shifts make the positive residual gauge large enough on their own.
    have hk_real : 0 ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv_nonneg : 0 ≤ (k : ℝ) / f := by
      exact div_nonneg hk_real hf_pos.le
    have hfirst : 1 ≤ ((k : ℝ) + f) / f := by
      have hf_ne : f ≠ 0 := ne_of_gt hf_pos
      have hrewrite : ((k : ℝ) + f) / f = (k : ℝ) / f + 1 := by
        field_simp [hf_ne]
      rw [hrewrite]
      linarith
    exact le_trans hfirst (le_max_left _ _)
  · -- Negative integer shifts are at most `-1`, so the negative residual gauge is large enough.
    have hk_le : k ≤ -1 := by omega
    have hk_real : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
    have hden_pos : 0 < 1 - f := by linarith
    have hsecond : 1 ≤ -((k : ℝ) + f) / (1 - f) := by
      rw [one_le_div hden_pos]
      linarith
    exact le_trans hsecond (le_max_right _ _)

/-- Every nonnegative point satisfying the aggregated row equation and integral on `I`
satisfies the Gomory mixed integer inequality when the right-hand side has positive
fractional part. -/
lemma gomoryMixedIntegerCut_valid_of_row
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (x : Fin n → ℝ)
    (hβ : 0 < Int.fract β)
    (hx_eq : α ⬝ᵥ x = β)
    (hx_nonneg : 0 ≤ x)
    (hx_int : ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)) :
    x ∈ gomory_mixed_integer_inequality I α β hβ := by
  rw [mem_gomory_mixed_integer_inequality_iff I α β hβ x]
  let π : Fin n → ℤ := gomory_mixed_integer_split_vector I α β
  let f : ℝ := Int.fract β
  have hf_pos : 0 < f := hβ
  have hf_lt : f < 1 := by
    simpa [f] using Int.fract_lt_one β
  obtain ⟨z, hz⟩ := gomorySplitVector_dot_integral I α β x hx_int
  have hresidual_sum : ∑ j : Fin n, (α j - π j) * x j = β - (z : ℝ) := by
    -- Separate the aggregated row into its split-integer part and its residual part.
    calc
      ∑ j : Fin n, (α j - π j) * x j
          = ∑ j : Fin n, α j * x j - ∑ j : Fin n, (π j : ℝ) * x j := by
              simp [sub_mul, Finset.sum_sub_distrib]
      _ = α ⬝ᵥ x - (z : ℝ) := by
            simp [dotProduct, π, hz]
      _ = β - (z : ℝ) := by rw [hx_eq]
  let k : ℤ := Int.floor β - z
  have hshift : β - (z : ℝ) = (k : ℝ) + f := by
    -- The residual sum has the same fractional part as `β`, shifted by an integer.
    have hdecomp' : (Int.floor β : ℝ) + Int.fract β = β := Int.floor_add_fract β
    have hdecomp : β = (Int.floor β : ℝ) + f := by
      dsimp [f]
      exact hdecomp'.symm
    calc
      β - (z : ℝ) = (Int.floor β : ℝ) + f - z := by
        conv_lhs => rw [hdecomp]
      _ = (Int.floor β : ℝ) - (z : ℝ) + f := by ring
      _ = ((Int.floor β - z : ℤ) : ℝ) + f := by
            rw [Int.cast_sub]
      _ = (k : ℝ) + f := by
            simp [k]
  have hleft_component :
      ∀ j : Fin n,
        ((α j - π j) / f) * x j ≤
          gomory_mixed_integer_inequality_coefficient I α β hβ j * x j := by
    intro j
    -- Each coefficient dominates the positive residual gauge, and `x_j` is nonnegative.
    have hcoeff :
        (α j - π j) / f ≤ gomory_mixed_integer_inequality_coefficient I α β hβ j := by
      rw [gomoryMixedIntegerCoeff_eq_max I α β hβ j]
      change
        (α j - (gomory_mixed_integer_split_vector I α β j : ℝ)) / Int.fract β ≤
          max ((α j - (gomory_mixed_integer_split_vector I α β j : ℝ)) / Int.fract β)
            (-(α j - (gomory_mixed_integer_split_vector I α β j : ℝ)) / (1 - Int.fract β))
      exact le_max_left _ _
    exact mul_le_mul_of_nonneg_right hcoeff (hx_nonneg j)
  have hright_component :
      ∀ j : Fin n,
        (-(α j - π j) / (1 - f)) * x j ≤
          gomory_mixed_integer_inequality_coefficient I α β hβ j * x j := by
    intro j
    -- The same coefficient also dominates the negative residual gauge.
    have hcoeff :
        -(α j - π j) / (1 - f) ≤ gomory_mixed_integer_inequality_coefficient I α β hβ j := by
      rw [gomoryMixedIntegerCoeff_eq_max I α β hβ j]
      change
        -(α j - (gomory_mixed_integer_split_vector I α β j : ℝ)) / (1 - Int.fract β) ≤
          max ((α j - (gomory_mixed_integer_split_vector I α β j : ℝ)) / Int.fract β)
            (-(α j - (gomory_mixed_integer_split_vector I α β j : ℝ)) / (1 - Int.fract β))
      exact le_max_right _ _
    exact mul_le_mul_of_nonneg_right hcoeff (hx_nonneg j)
  have hleft_sum :
      (β - (z : ℝ)) / f ≤
        ∑ j : Fin n, gomory_mixed_integer_inequality_coefficient I α β hβ j * x j := by
    -- Summing the pointwise lower bounds controls the positive residual gauge of the row.
    calc
      (β - (z : ℝ)) / f = (∑ j : Fin n, (α j - π j) * x j) / f := by
        rw [← hresidual_sum]
      _ = ∑ j : Fin n, ((α j - π j) / f) * x j := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [div_eq_mul_inv]
            ring
      _ ≤ ∑ j : Fin n, gomory_mixed_integer_inequality_coefficient I α β hβ j * x j := by
            exact Finset.sum_le_sum fun j _ ↦ hleft_component j
  have hright_sum :
      -((β - (z : ℝ)) / (1 - f)) ≤
        ∑ j : Fin n, gomory_mixed_integer_inequality_coefficient I α β hβ j * x j := by
    -- Summing the pointwise lower bounds also controls the negative residual gauge.
    calc
      -((β - (z : ℝ)) / (1 - f))
          = -((∑ j : Fin n, (α j - π j) * x j) / (1 - f)) := by
              rw [← hresidual_sum]
      _ = ∑ j : Fin n, -((α j - π j) * x j * (1 - f)⁻¹) := by
            rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
      _ = ∑ j : Fin n, (-(α j - π j) / (1 - f)) * x j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [div_eq_mul_inv]
            ring
      _ ≤ ∑ j : Fin n, gomory_mixed_integer_inequality_coefficient I α β hβ j * x j := by
            exact Finset.sum_le_sum fun j _ ↦ hright_component j
  have hmax :
      max ((β - (z : ℝ)) / f) (-((β - (z : ℝ)) / (1 - f))) ≤
        ∑ j : Fin n, gomory_mixed_integer_inequality_coefficient I α β hβ j * x j := by
    exact max_le_iff.mpr ⟨hleft_sum, hright_sum⟩
  -- The residual sum is an integer shift of `f`, so one of the MIR gauges is at least `1`.
  calc
    1 ≤ max (((k : ℝ) + f) / f) (-((k : ℝ) + f) / (1 - f)) := by
          exact one_le_max_of_integer_shift f hf_pos hf_lt k
    _ = max (((k : ℝ) + f) / f) (-(((k : ℝ) + f) / (1 - f))) := by
          rw [neg_div]
    _ = max ((β - (z : ℝ)) / f) (-((β - (z : ℝ)) / (1 - f))) := by
          rw [hshift]
    _ ≤ ∑ j : Fin n, gomory_mixed_integer_inequality_coefficient I α β hβ j * x j := hmax

variable {m : ℕ}

/-- Let `P = {x ∈ ℝ_+^n | A x = b}` and use the real row multiplier `u` to aggregate
the equations. If the aggregated right-hand side has positive fractional part, then the
normalized Gomory mixed integer cut is valid for every point of `P` integral on `I`. -/
theorem gomoryMixedIntegerCut_valid_of_standardForm
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (u : Fin m → ℝ)
    (hβ : 0 < Int.fract (u ⬝ᵥ b)) :
    LinearProgramming.standardEqualityForm A b ∩
        {x : Fin n → ℝ | ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)} ⊆
      gomory_mixed_integer_inequality I (u ᵥ* A) (u ⬝ᵥ b) hβ := by
  intro x hx
  rcases (LinearProgramming.mem_standardEqualityForm_inter_integral_iff A b I x).1 hx with
    ⟨hAx, hx_nonneg, hx_int⟩
  -- Apply the generic one-row MIR validity lemma to the aggregated equation `u * A x = u * b`.
  refine gomoryMixedIntegerCut_valid_of_row I (u ᵥ* A) (u ⬝ᵥ b) x
    hβ ?_ hx_nonneg hx_int
  -- The aggregated row equality follows from `A x = b` by associativity of matrix-vector
  -- multiplication with the row-vector dot product.
  calc
    (u ᵥ* A) ⬝ᵥ x = u ⬝ᵥ (A *ᵥ x) := by
      symm
      exact Matrix.dotProduct_mulVec u A x
    _ = u ⬝ᵥ b := by rw [hAx]

/-- The normalized Gomory mixed-integer coefficient of a tableau row with positive fractional
right-hand side, using the first `p` coordinates as integer variables. In the tableau
interpretation, `a` is extended by zero outside the nonbasic indices. -/
@[expose] def prefixGomoryCoefficient
    (p : ℕ)
    (a : Fin n → ℝ)
    (b : ℝ)
    (hfrac : 0 < Int.fract b)
    (j : Fin n) : ℝ :=
  gomory_mixed_integer_inequality_coefficient
    (Finset.univ.filter fun h : Fin n ↦ h.1 < p)
    a
    b
    hfrac
    j

/-- The normalized Gomory mixed-integer halfspace for a tableau row with positive fractional
right-hand side and the first `p` coordinates designated as integer variables. -/
@[expose] def prefixGomoryCut
    (p : ℕ)
    (a : Fin n → ℝ)
    (b : ℝ)
    (hfrac : 0 < Int.fract b) : Set (Fin n → ℝ) :=
  gomory_mixed_integer_inequality
    (Finset.univ.filter fun j : Fin n ↦ j.1 < p)
    a
    b
    hfrac

/-- Membership in the prefix Gomory mixed-integer cut means that the full coordinate sum
with the prefix Gomory coefficients is at least one. -/
theorem mem_prefixGomoryCut_iff
    (p : ℕ)
    (a : Fin n → ℝ)
    (b : ℝ)
    (hfrac : 0 < Int.fract b)
    (x : Fin n → ℝ) :
    x ∈ prefixGomoryCut p a b hfrac ↔
      1 ≤ ∑ j : Fin n, prefixGomoryCoefficient p a b hfrac j * x j := by
  rw [prefixGomoryCut, mem_gomory_mixed_integer_inequality_iff]
  rfl

/-- The scalar Gomory function for integer variables, the minimum of the lower and upper
fractional gaps of `r` divided by `1 - f` and `f`, respectively. -/
@[expose] def gomoryIntegerFunction
    (f : ℝ)
    (r : ℝ) : ℝ :=
  min
    ((r - (Int.floor r : ℝ)) / (1 - f))
    ((((Int.floor r : ℝ) + 1) - r) / f)

/-- The integer-variable Gomory function is the minimum of the two normalized gaps from
`r` to `⌊r⌋` and `⌊r⌋ + 1`. -/
theorem gomoryIntegerFunction_def
    (f : ℝ)
    (r : ℝ) :
    gomoryIntegerFunction f r =
      min
        ((r - (Int.floor r : ℝ)) / (1 - f))
        ((((Int.floor r : ℝ) + 1) - r) / f) :=
  rfl

/-- The scalar Gomory function for continuous variables, the maximum of the signed ratios
`r / (1 - f)` and `(-r) / f`. -/
@[expose] def gomoryContinuousFunction
    (f : ℝ)
    (r : ℝ) : ℝ :=
  max (r / (1 - f)) ((-r) / f)

/-- The continuous-variable Gomory function evaluates to the larger of the two signed ratios. -/
theorem gomoryContinuousFunction_def
    (f : ℝ)
    (r : ℝ) :
    gomoryContinuousFunction f r = max (r / (1 - f)) ((-r) / f) :=
  rfl

/-- The integer-variable Gomory function is expressed by the fractional part of its argument
and the complementary gap to the next integer. -/
theorem gomoryIntegerFunction_eq_fract
    (f r : ℝ) :
    gomoryIntegerFunction f r =
      min (Int.fract r / (1 - f)) ((1 - Int.fract r) / f) := by
  -- The two numerators are the lower and upper fractional gaps of `r`.
  have hlower : r - (Int.floor r : ℝ) = Int.fract r := by
    linarith [Int.floor_add_fract r]
  have hupper : (Int.floor r : ℝ) + 1 - r = 1 - Int.fract r := by
    linarith [Int.floor_add_fract r]
  rw [gomoryIntegerFunction, hlower, hupper]

/-- At a fractional right-hand side, the prefix Gomory coefficient is the scalar integer or
continuous Gomory function evaluated at the negated row coefficient, according to the index. -/
theorem prefixGomoryCoefficient_eq_functionForm
    (a : Fin n → ℝ)
    (b : ℝ)
    (hfrac : 0 < Int.fract b ∧ Int.fract b < 1)
    (j : Fin n) :
    prefixGomoryCoefficient p a b hfrac.1 j =
      if j.1 < p then
        gomoryIntegerFunction (Int.fract b) (-a j)
      else
        gomoryContinuousFunction (Int.fract b) (-a j) := by
  classical
  have hfpos : 0 < Int.fract b := by
    exact hfrac.1
  have hflt : Int.fract b < 1 := by
    exact hfrac.2
  rw [prefixGomoryCoefficient,
    gomory_mixed_integer_inequality_coefficient_eq]
  by_cases hj : j.1 < p
  · have hj_mem : j ∈ Finset.univ.filter (fun h : Fin n ↦ h.1 < p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    simp only [ite_eq_left hj_mem, ite_eq_left hj]
    by_cases hfract : Int.fract (a j) = 0
    · -- Integral `a_j` gives zero on both sides.
      have hnegzero : Int.fract (-a j) = 0 := Int.fract_neg_eq_zero.mpr hfract
      rw [gomoryIntegerFunction_eq_fract, hnegzero]
      simp [hfract, hfpos.le]
    · have hneg : Int.fract (-a j) = 1 - Int.fract (a j) := Int.fract_neg hfract
      have hfunction :
          gomoryIntegerFunction (Int.fract b) (-a j) =
            min
              ((1 - Int.fract (a j)) / (1 - Int.fract b))
              (Int.fract (a j) / Int.fract b) := by
        rw [gomoryIntegerFunction_eq_fract, hneg]
        congr 1
        ring
      rw [hfunction]
      by_cases hle : Int.fract (a j) ≤ Int.fract b
      · -- For `fract a_j ≤ fract b`, the lower-gap normalized ratio is the minimum.
        have hratio :
            Int.fract (a j) / Int.fract b ≤
              (1 - Int.fract (a j)) / (1 - Int.fract b) := by
          apply (div_le_div_iff₀ hfpos (sub_pos.mpr hflt)).2
          nlinarith
        rw [ite_eq_left hle, min_eq_right hratio]
      · -- Above `fract b`, the complementary normalized ratio is the minimum.
        have hratio :
            (1 - Int.fract (a j)) / (1 - Int.fract b) ≤
              Int.fract (a j) / Int.fract b := by
          apply (div_le_div_iff₀ (sub_pos.mpr hflt) hfpos).2
          nlinarith [lt_of_not_ge hle]
        rw [ite_eq_right hle, min_eq_left hratio]
  · have hj_notmem : j ∉ Finset.univ.filter (fun h : Fin n ↦ h.1 < p) := by
      intro hj_mem
      exact hj (Finset.mem_filter.mp hj_mem).2
    simp only [ite_eq_right hj_notmem, ite_eq_right hj]
    have hfunction :
        gomoryContinuousFunction (Int.fract b) (-a j) =
          max ((-a j) / (1 - Int.fract b)) (a j / Int.fract b) := by
      rw [gomoryContinuousFunction]
      congr 1
      ring
    rw [hfunction]
    by_cases ha_nonneg : 0 ≤ a j
    · -- For a nonnegative tableau coefficient, the `a_j / f` branch is maximal.
      have hratio :
          (-a j) / (1 - Int.fract b) ≤ a j / Int.fract b :=
        le_trans
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha_nonneg)
            (sub_pos.mpr hflt).le)
          (div_nonneg ha_nonneg hfpos.le)
      rw [ite_eq_left ha_nonneg, max_eq_right hratio]
    · -- For a negative tableau coefficient, the complementary branch is maximal.
      have ha_neg : a j < 0 := lt_of_not_ge ha_nonneg
      have hratio :
          a j / Int.fract b ≤ (-a j) / (1 - Int.fract b) :=
        le_trans
          (div_nonpos_of_nonpos_of_nonneg ha_neg.le hfpos.le)
          (div_nonneg (neg_nonneg.mpr ha_neg.le) (sub_pos.mpr hflt).le)
      rw [ite_eq_right ha_nonneg, max_eq_left hratio]

end ReasLib.Optimization.IntegerProgramming

end
