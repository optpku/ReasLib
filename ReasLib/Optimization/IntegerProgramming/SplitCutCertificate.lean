/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitDisjunction
import ReasLib.LinearAlgebra.Matrix.Snoc
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import ReasLib.Optimization.Constraints.ValidInequality.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-cut certificates

The cut-generating cone encodes an inequality together with nonnegative row
multipliers for each split branch. When both branches are nonempty, the cone
certifies exactly the inequalities valid on the split hull. A point lies outside
the hull exactly when some certificate has negative slack at that point.

An inequality that cuts a point of the base polyhedron must use a positive
multiplier for each split bound. The module defines normalizations using the sum
of the two split multipliers or the sum of all multipliers.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.5.
-/

public section

open scoped BigOperators Matrix SplitHullNotation

/-- A point of the cut-generating linear program data set `C`, with coordinates
`(α, β, u, u₀, v, v₀)`. -/
structure SplitCutCertificate (m n : ℕ) where
  α : Fin n → ℝ
  β : ℝ
  u : Fin m → ℝ
  u0 : ℝ
  v : Fin m → ℝ
  v0 : ℝ

namespace SplitCutCertificate

variable {m n : ℕ}

/-- The cut-generating cone for the base system `A *ᵥ x ≤ b` and integer split `(π, π₀)`.
Its coordinates encode an inequality and nonnegative multipliers for each augmented branch. -/
@[expose] def cone
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (π : Fin n → ℤ)
    (π0 : ℤ) : Set (SplitCutCertificate m n) :=
  {ζ |
    ζ.α = ζ.u ᵥ* A + ζ.u0 • (fun i ↦ (π i : ℝ)) ∧
      ζ.α = ζ.v ᵥ* A - ζ.v0 • (fun i ↦ (π i : ℝ)) ∧
      ζ.u ⬝ᵥ b + ζ.u0 * (π0 : ℝ) ≤ ζ.β ∧
      ζ.v ⬝ᵥ b - ζ.v0 * ((π0 : ℝ) + 1) ≤ ζ.β ∧
      0 ≤ ζ.u ∧
      0 ≤ ζ.u0 ∧
      0 ≤ ζ.v ∧
      0 ≤ ζ.v0}

/-- A certificate lies in the cut-generating cone exactly when both multiplier pairs are
nonnegative, reproduce its inequality coefficients, and give bounds at most its inequality bound. -/
theorem mem_cone_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    (ζ : SplitCutCertificate m n) :
    ζ ∈ cone A b π π0 ↔
      ζ.α = ζ.u ᵥ* A + ζ.u0 • (fun i ↦ (π i : ℝ)) ∧
        ζ.α = ζ.v ᵥ* A - ζ.v0 • (fun i ↦ (π i : ℝ)) ∧
        ζ.u ⬝ᵥ b + ζ.u0 * (π0 : ℝ) ≤ ζ.β ∧
        ζ.v ⬝ᵥ b - ζ.v0 * ((π0 : ℝ) + 1) ≤ ζ.β ∧
        0 ≤ ζ.u ∧
        0 ≤ ζ.u0 ∧
        0 ≤ ζ.v ∧
        0 ≤ ζ.v0 :=
  Iff.rfl

/-- The objective value `β - α x̄` attached to a cut-generating certificate. -/
@[expose] noncomputable def objective
    (xBar : Fin n → ℝ)
    (ζ : SplitCutCertificate m n) : ℝ :=
  ζ.β - ζ.α ⬝ᵥ xBar

/-- If both branches are nonempty, an inequality `α ⬝ᵥ x ≤ β` is valid on their split hull
exactly when the cut-generating cone contains a certificate with coefficients `α` and bound `β`. -/
theorem valid_inequality_iff_exists
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    (h_lower : Set.Nonempty (split_branch_lower (primal_feasible_region A b) π π0))
    (h_upper : Set.Nonempty (split_branch_upper (primal_feasible_region A b) π π0))
    (α : Fin n → ℝ)
    (β : ℝ) :
    is_valid_inequality ((primal_feasible_region A b)^(π, π0)) α β ↔
      ∃ ζ ∈ cone A b π π0, ζ.α = α ∧ ζ.β = β := by
  let lowerA : Matrix (Fin (m + 1)) (Fin n) ℝ := Fin.snoc A (fun j ↦ (π j : ℝ))
  let lowerb : Fin (m + 1) → ℝ := Fin.snoc b (π0 : ℝ)
  let upperA : Matrix (Fin (m + 1)) (Fin n) ℝ := Fin.snoc A (fun j ↦ -((π j : ℝ)))
  let upperb : Fin (m + 1) → ℝ := Fin.snoc b (-((π0 : ℝ) + 1))
  constructor
  · intro hvalid
    -- Restrict hull validity to the two augmented systems.
    have hvalidUnion :
        is_valid_inequality
          (split_branch_lower (primal_feasible_region A b) π π0 ∪
            split_branch_upper (primal_feasible_region A b) π π0)
          α β := by
      simpa [split_hull] using
        (is_valid_inequality_convexHull_iff
          (S :=
            split_branch_lower (primal_feasible_region A b) π π0 ∪
              split_branch_upper (primal_feasible_region A b) π π0)
          (α := α) (β := β)).1 hvalid
    have hvalidLower :
        is_valid_inequality (split_branch_lower (primal_feasible_region A b) π π0) α β := by
      rw [is_valid_inequality_iff] at hvalidUnion ⊢
      intro x hx
      exact hvalidUnion (Or.inl hx)
    have hvalidUpper :
        is_valid_inequality (split_branch_upper (primal_feasible_region A b) π π0) α β := by
      rw [is_valid_inequality_iff] at hvalidUnion ⊢
      intro x hx
      exact hvalidUnion (Or.inr hx)
    have hLowerNonempty : Set.Nonempty (primal_feasible_region lowerA lowerb) := by
      simpa [lowerA, lowerb, split_branch_lower_eq_primal_feasible_region] using h_lower
    have hUpperNonempty : Set.Nonempty (primal_feasible_region upperA upperb) := by
      simpa [upperA, upperb, split_branch_upper_eq_primal_feasible_region] using h_upper
    have hvalidLowerMatrix : is_valid_inequality (primal_feasible_region lowerA lowerb) α β := by
      simpa [lowerA, lowerb, split_branch_lower_eq_primal_feasible_region] using hvalidLower
    have hvalidUpperMatrix : is_valid_inequality (primal_feasible_region upperA upperb) α β := by
      simpa [upperA, upperb, split_branch_upper_eq_primal_feasible_region] using hvalidUpper
    rcases
      (is_valid_inequality.iff_exists_nonneg_row_multiplier lowerA lowerb α β hLowerNonempty).1
        hvalidLowerMatrix with
      ⟨uLower, huLower_nonneg, huLower_row, huLower_rhs⟩
    rcases
      (is_valid_inequality.iff_exists_nonneg_row_multiplier upperA upperb α β hUpperNonempty).1
        hvalidUpperMatrix with
      ⟨uUpper, huUpper_nonneg, huUpper_row, huUpper_rhs⟩
    let ζ : SplitCutCertificate m n :=
      { α := α
        β := β
        u := fun i ↦ uLower i.castSucc
        u0 := uLower (Fin.last m)
        v := fun i ↦ uUpper i.castSucc
        v0 := uUpper (Fin.last m) }
    refine ⟨ζ, ?_, rfl, rfl⟩
    rw [mem_cone_iff]
    dsimp [ζ, lowerA, lowerb, upperA, upperb]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Decompose the lower multiplier identity into `(u, u₀)`.
      calc
        α = uLower ᵥ* Fin.snoc A (fun j ↦ (π j : ℝ)) := huLower_row.symm
        _ = (fun i ↦ uLower i.castSucc) ᵥ* A + uLower (Fin.last m) • (fun j ↦ (π j : ℝ)) := by
          rw [Matrix.vecMul_snoc]
    · -- Decompose the upper multiplier identity into `(v, v₀)`.
      calc
        α = uUpper ᵥ* Fin.snoc A (fun j ↦ -((π j : ℝ))) := huUpper_row.symm
        _ = (fun i ↦ uUpper i.castSucc) ᵥ* A +
              uUpper (Fin.last m) • (fun j ↦ -((π j : ℝ))) := by
              rw [Matrix.vecMul_snoc]
        _ = (fun i ↦ uUpper i.castSucc) ᵥ* A -
              uUpper (Fin.last m) • (fun j ↦ (π j : ℝ)) := by
              ext j
              simp [sub_eq_add_neg]
    · -- The lower right-hand side bound becomes `u b + u₀ π₀ ≤ β`.
      calc
        (fun i ↦ uLower i.castSucc) ⬝ᵥ b + uLower (Fin.last m) * (π0 : ℝ)
            = uLower ⬝ᵥ Fin.snoc b (π0 : ℝ) := by
                rw [dotProduct_snoc_right]
        _ ≤ β := huLower_rhs
    · -- The upper right-hand side bound becomes `v b - v₀ (π₀ + 1) ≤ β`.
      calc
        (fun i ↦ uUpper i.castSucc) ⬝ᵥ b - uUpper (Fin.last m) * ((π0 : ℝ) + 1)
            = uUpper ⬝ᵥ Fin.snoc b (-((π0 : ℝ) + 1)) := by
                rw [dotProduct_snoc_right]
                ring
        _ ≤ β := huUpper_rhs
    · intro i
      exact huLower_nonneg i.castSucc
    · exact huLower_nonneg (Fin.last m)
    · intro i
      exact huUpper_nonneg i.castSucc
    · exact huUpper_nonneg (Fin.last m)
  · rintro ⟨ζ, hζ, hα, hβ⟩
    rw [mem_cone_iff] at hζ
    rcases hζ with
      ⟨hLower_row, hUpper_row, hLower_rhs, hUpper_rhs, hu_nonneg, hu0_nonneg, hv_nonneg,
        hv0_nonneg⟩
    have hLowerNonempty : Set.Nonempty (primal_feasible_region lowerA lowerb) := by
      simpa [lowerA, lowerb, split_branch_lower_eq_primal_feasible_region] using h_lower
    have hUpperNonempty : Set.Nonempty (primal_feasible_region upperA upperb) := by
      simpa [upperA, upperb, split_branch_upper_eq_primal_feasible_region] using h_upper
    have hvalidLowerMatrix : is_valid_inequality (primal_feasible_region lowerA lowerb) α β := by
      -- Reassemble the lower multiplier on the augmented system.
      refine
        (is_valid_inequality.iff_exists_nonneg_row_multiplier lowerA lowerb α β hLowerNonempty).2 ?_
      refine ⟨Fin.snoc ζ.u ζ.u0, ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_)
        · simpa using hu0_nonneg
        · simpa using hu_nonneg i
      · calc
          (Fin.snoc ζ.u ζ.u0) ᵥ* lowerA = ζ.u ᵥ* A + ζ.u0 • (fun i ↦ (π i : ℝ)) := by
            rw [Matrix.vecMul_snoc]
            ext i
            simp
          _ = ζ.α := hLower_row.symm
          _ = α := hα
      · calc
          (Fin.snoc ζ.u ζ.u0) ⬝ᵥ lowerb = ζ.u ⬝ᵥ b + ζ.u0 * (π0 : ℝ) := by
            rw [dotProduct_snoc_right]
            simp
          _ ≤ ζ.β := hLower_rhs
          _ = β := hβ
    have hvalidUpperMatrix : is_valid_inequality (primal_feasible_region upperA upperb) α β := by
      -- The upper certificate is handled by the signed augmented row system.
      refine
        (is_valid_inequality.iff_exists_nonneg_row_multiplier upperA upperb α β hUpperNonempty).2 ?_
      refine ⟨Fin.snoc ζ.v ζ.v0, ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_)
        · simpa using hv0_nonneg
        · simpa using hv_nonneg i
      · calc
          (Fin.snoc ζ.v ζ.v0) ᵥ* upperA = ζ.v ᵥ* A + ζ.v0 • (fun i ↦ -((π i : ℝ))) := by
            rw [Matrix.vecMul_snoc]
            ext i
            simp
          _ = ζ.α := by
            rw [hUpper_row]
            ext i
            simp [sub_eq_add_neg]
          _ = α := hα
      · calc
          (Fin.snoc ζ.v ζ.v0) ⬝ᵥ upperb = ζ.v ⬝ᵥ b - ζ.v0 * ((π0 : ℝ) + 1) := by
            rw [dotProduct_snoc_right]
            simp
            ring
          _ ≤ ζ.β := hUpper_rhs
          _ = β := hβ
    have hvalidLower :
        is_valid_inequality (split_branch_lower (primal_feasible_region A b) π π0) α β := by
      simpa [lowerA, lowerb, split_branch_lower_eq_primal_feasible_region] using hvalidLowerMatrix
    have hvalidUpper :
        is_valid_inequality (split_branch_upper (primal_feasible_region A b) π π0) α β := by
      simpa [upperA, upperb, split_branch_upper_eq_primal_feasible_region] using hvalidUpperMatrix
    have hvalidUnion :
        is_valid_inequality
          (split_branch_lower (primal_feasible_region A b) π π0 ∪
            split_branch_upper (primal_feasible_region A b) π π0)
          α β := by
      rw [is_valid_inequality_iff]
      intro x hx
      rcases hx with hx | hx
      · exact is_valid_inequality_iff.mp hvalidLower hx
      · exact is_valid_inequality_iff.mp hvalidUpper hx
    -- Validity on the union is equivalent to validity on the split hull
    -- by convexity of the halfspace.
    simpa [split_hull] using
      (is_valid_inequality_convexHull_iff
        (S :=
          split_branch_lower (primal_feasible_region A b) π π0 ∪
            split_branch_upper (primal_feasible_region A b) π π0)
        (α := α) (β := β)).2 hvalidUnion

/-- A cone certificate whose inequality fails on the base polyhedron has strictly positive
split multipliers `u₀` and `v₀`. -/
theorem split_scalars_pos_of_not_valid
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    {ζ : SplitCutCertificate m n}
    (hζ : ζ ∈ cone A b π π0)
    (hnot_valid : ¬ is_valid_inequality (primal_feasible_region A b) ζ.α ζ.β) :
    0 < ζ.u0 ∧ 0 < ζ.v0 := by
  rw [mem_cone_iff] at hζ
  rcases hζ with
    ⟨hLower_row, hUpper_row, hLower_rhs, hUpper_rhs, hu_nonneg, hu0_nonneg, hv_nonneg,
      hv0_nonneg⟩
  have hP_nonempty : Set.Nonempty (primal_feasible_region A b) := by
    by_contra hEmpty
    apply hnot_valid
    rw [is_valid_inequality_iff]
    intro x hx
    exact (hEmpty ⟨x, hx⟩).elim
  have hu0_ne : ζ.u0 ≠ 0 := by
    intro hu0_zero
    have hvalid : is_valid_inequality (primal_feasible_region A b) ζ.α ζ.β := by
      -- If `u₀ = 0`, the lower multiplier already certifies validity on the base polyhedron.
      refine
        (is_valid_inequality.iff_exists_nonneg_row_multiplier A b ζ.α ζ.β hP_nonempty).2 ?_
      refine ⟨ζ.u, hu_nonneg, ?_, ?_⟩
      · simpa [hu0_zero] using hLower_row.symm
      · simpa [hu0_zero] using hLower_rhs
    exact hnot_valid hvalid
  have hv0_ne : ζ.v0 ≠ 0 := by
    intro hv0_zero
    have hvalid : is_valid_inequality (primal_feasible_region A b) ζ.α ζ.β := by
      -- If `v₀ = 0`, the upper multiplier also collapses to a base-polyhedron certificate.
      refine
        (is_valid_inequality.iff_exists_nonneg_row_multiplier A b ζ.α ζ.β hP_nonempty).2 ?_
      refine ⟨ζ.v, hv_nonneg, ?_, ?_⟩
      · simpa [hv0_zero, sub_eq_add_neg] using hUpper_row.symm
      · simpa [hv0_zero, sub_eq_add_neg] using hUpper_rhs
    exact hnot_valid hvalid
  -- Combine nonnegativity from the cone with nonvanishing to get strict positivity.
  exact
    ⟨lt_of_le_of_ne hu0_nonneg (Ne.symm hu0_ne), lt_of_le_of_ne hv0_nonneg (Ne.symm hv0_ne)⟩

/-- If both split branches are nonempty, `xBar` belongs to their split hull exactly when
no certificate in the cut-generating cone has negative objective `β - α ⬝ᵥ xBar`. -/
theorem mem_split_hull_iff_no_negative
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    (h_lower : Set.Nonempty (split_branch_lower (primal_feasible_region A b) π π0))
    (h_upper : Set.Nonempty (split_branch_upper (primal_feasible_region A b) π π0))
    (xBar : Fin n → ℝ) :
    xBar ∈ ((primal_feasible_region A b)^(π, π0)) ↔
      ¬ ∃ ζ ∈ cone A b π π0, objective xBar ζ < 0 := by
  constructor
  · intro hxBar hneg
    rcases hneg with ⟨ζ, hζ, hobj⟩
    -- A negative objective would contradict validity of the certificate inequality at `xBar`.
    have hvalid :
        is_valid_inequality ((primal_feasible_region A b)^(π, π0)) ζ.α ζ.β := by
      exact
        (valid_inequality_iff_exists
          A b π π0 h_lower h_upper ζ.α ζ.β).2 ⟨ζ, hζ, rfl, rfl⟩
    have hbound : ζ.α ⬝ᵥ xBar ≤ ζ.β := is_valid_inequality_iff.mp hvalid hxBar
    dsimp [objective] at hobj
    linarith
  · intro hno
    by_contra hxBar_not_mem
    have hSplit : is_polyhedron ((primal_feasible_region A b)^(π, π0)) :=
      split_hull_is_polyhedron A b π π0
    obtain ⟨α, β, hvalid, hlt⟩ :=
      exists_valid_inequality_of_not_mem_closed_convex _ xBar
        hSplit.convex hSplit.isClosed hxBar_not_mem
    rcases
      (valid_inequality_iff_exists
        A b π π0 h_lower h_upper α β).1 hvalid with
      ⟨ζ, hζ, hζα, hζβ⟩
    apply hno
    refine ⟨ζ, hζ, ?_⟩
    rw [objective, hζα, hζβ]
    linarith

/-- Scalar normalization requires `u₀ + v₀ = 1`, the normalization used for a certificate
whose inequality is invalid on the base polyhedron. -/
@[expose] def scalarNormalized
    (ζ : SplitCutCertificate m n) : Prop :=
  ζ.u0 + ζ.v0 = 1

/-- Characterization of `scalarNormalized` by the scalar identity `u₀ + v₀ = 1`. -/
theorem scalarNormalized_iff
    (ζ : SplitCutCertificate m n) :
    scalarNormalized ζ ↔ ζ.u0 + ζ.v0 = 1 :=
  Iff.rfl

/-- Balas' standard normalization requires the total of both row multiplier sums and both
split scalars to be one. -/
@[expose] def standardNormalized
    (ζ : SplitCutCertificate m n) : Prop :=
  (∑ i, ζ.u i) + ζ.u0 + (∑ i, ζ.v i) + ζ.v0 = 1

/-- Characterization of `standardNormalized` by Balas' standard normalization
identity. -/
theorem standardNormalized_iff
    (ζ : SplitCutCertificate m n) :
    standardNormalized ζ ↔
      (∑ i, ζ.u i) + ζ.u0 + (∑ i, ζ.v i) + ζ.v0 = 1 :=
  Iff.rfl

end SplitCutCertificate
