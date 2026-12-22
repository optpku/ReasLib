/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import ReasLib.Optimization.IntegerProgramming.SplitCuts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed integer rounding and split closures

A mixed integer rounding inequality is obtained by rounding an aggregate with
integer coefficients on the designated integer coordinates and compensating
for its nonnegative slack. The mixed integer rounding closure consists of the
points of the relaxation that satisfy all such inequalities.

Each rounding inequality is valid on its corresponding split hull. For a
finite linear system, the basic split cuts can in turn be recovered from
rounding inequalities, so the two closures agree.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.1.
-/

open scoped Matrix SplitHullNotation

public section

variable {m n : ℕ}

/-- An inequality `a x ≤ δ` is a mixed integer rounding inequality for `P` relative to the
integer-coordinate set `I` if it comes from the variable-aggregation MIR construction. -/
@[expose] def is_mixed_integer_rounding_inequality
    (I : Set (Fin n))
    (P : Set (Fin n → ℝ))
    (a : Fin n → ℝ)
    (δ : ℝ) : Prop :=
  ∃ π : Fin n → ℤ, ∃ c : Fin n → ℝ, ∃ γ β : ℝ,
    (∀ j : Fin n, j ∉ I → π j = 0) ∧
    (∀ x : Fin n → ℝ, x ∈ P →
      (fun i : Fin n ↦ (π i : ℝ)) ⬝ᵥ x - (γ - c ⬝ᵥ x) ≤ β) ∧
    (∀ x : Fin n → ℝ, x ∈ P → c ⬝ᵥ x ≤ γ) ∧
    a = (fun i : Fin n ↦ (π i : ℝ) + c i / (1 - Int.fract β)) ∧
    δ = (⌊β⌋ : ℝ) + γ / (1 - Int.fract β)

/-- A valid inequality on `P` is a mixed integer rounding inequality for any
integer-coordinate set `I`, using the zero split normal and the original inequality
as the correction bound. -/
theorem is_valid_inequality.is_mixed_integer_rounding_inequality
    {I : Set (Fin n)} {P : Set (Fin n → ℝ)} {a : Fin n → ℝ} {δ : ℝ}
    (h : is_valid_inequality P a δ) : is_mixed_integer_rounding_inequality I P a δ := by
  have hvalid := is_valid_inequality_iff.mp h
  refine ⟨fun _ ↦ 0, a, δ, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rfl
  · intro x hx
    have hzero : (fun _ : Fin n ↦ ((0 : ℤ) : ℝ)) ⬝ᵥ x = 0 := by
      simp [dotProduct]
    rw [hzero]
    linarith [hvalid hx]
  · intro x hx
    exact hvalid hx
  · ext i
    simp
  · simp

/-- The mixed integer rounding closure `P^MIR[I]` of `P` is the set of points of `P`
satisfying every mixed integer rounding inequality supported on `I`. -/
@[expose] def mixed_integer_rounding_closure
    (I : Set (Fin n))
    (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  P ∩ {x : Fin n → ℝ |
    ∀ a : Fin n → ℝ, ∀ δ : ℝ,
      is_mixed_integer_rounding_inequality I P a δ → a ⬝ᵥ x ≤ δ}

/-- Membership in `P^MIR[I]` means belonging to `P` and satisfying every mixed integer rounding
inequality for `P` relative to `I`. -/
@[simp] theorem mem_mixed_integer_rounding_closure_iff
    (I : Set (Fin n))
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ mixed_integer_rounding_closure I P ↔
      x ∈ P ∧
        ∀ a : Fin n → ℝ, ∀ δ : ℝ,
          is_mixed_integer_rounding_inequality I P a δ → a ⬝ᵥ x ≤ δ :=
  Iff.rfl

/-- The dot product with the MIR coefficient vector separates into the
integral split term and the scaled correction term. -/
private lemma mirWitnessDot_eq
    (π : Fin n → ℤ)
    (c x : Fin n → ℝ)
    (β : ℝ) :
    (fun i : Fin n ↦ (π i : ℝ) + c i / (1 - Int.fract β)) ⬝ᵥ x =
      Int.realDotProduct π x + c ⬝ᵥ x / (1 - Int.fract β) := by
  -- Rewrite the coefficient vector as a sum of the split row and a scalar multiple.
  have hdecomp :
      (fun i : Fin n ↦ (π i : ℝ) + c i / (1 - Int.fract β)) =
        (fun i : Fin n ↦ (π i : ℝ)) + (1 / (1 - Int.fract β)) • c := by
    ext i
    simp [div_eq_mul_inv, mul_comm]
  rw [hdecomp, add_dotProduct, smul_dotProduct, Int.realDotProduct]
  ring

/-- If the correction bound `c ⬝ᵥ z ≤ γ` holds on `P`, the MIR inequality holds
on the lower split branch at threshold `⌊β⌋`. -/
private lemma mirInequalityValidOnLowerBranch
    {P : Set (Fin n → ℝ)}
    {π : Fin n → ℤ}
    {c : Fin n → ℝ}
    {γ β : ℝ}
    {y : Fin n → ℝ}
    (hc : ∀ z : Fin n → ℝ, z ∈ P → c ⬝ᵥ z ≤ γ)
    (hy : y ∈ split_branch_lower P π (⌊β⌋)) :
    (fun i : Fin n ↦ (π i : ℝ) + c i / (1 - Int.fract β)) ⬝ᵥ y ≤
      (⌊β⌋ : ℝ) + γ / (1 - Int.fract β) := by
  rcases (mem_split_branch_lower_iff.mp hy) with ⟨hyP, hyLower⟩
  have hden_pos : 0 < 1 - Int.fract β := by
    linarith [Int.fract_lt_one β]
  have hscaled :
      (1 - Int.fract β) * Int.realDotProduct π y + c ⬝ᵥ y ≤
        (1 - Int.fract β) * (⌊β⌋ : ℝ) + γ := by
    have hbranch :
        (1 - Int.fract β) * Int.realDotProduct π y ≤
          (1 - Int.fract β) * (⌊β⌋ : ℝ) := by
      exact mul_le_mul_of_nonneg_left hyLower hden_pos.le
    have hcorr : c ⬝ᵥ y ≤ γ := hc y hyP
    -- The lower-branch bound supplies the split term, and `c y ≤ γ` supplies the correction term.
    nlinarith
  -- Rewrite the MIR left-hand side into a single denominator and divide by the positive factor.
  rw [mirWitnessDot_eq]
  calc
    Int.realDotProduct π y + c ⬝ᵥ y / (1 - Int.fract β) =
        ((1 - Int.fract β) * Int.realDotProduct π y + c ⬝ᵥ y) / (1 - Int.fract β) := by
          field_simp [hden_pos.ne']
    _ ≤ ((1 - Int.fract β) * (⌊β⌋ : ℝ) + γ) / (1 - Int.fract β) := by
          exact div_le_div_of_nonneg_right hscaled hden_pos.le
    _ = (⌊β⌋ : ℝ) + γ / (1 - Int.fract β) := by
          field_simp [hden_pos.ne']

/-- If the aggregated bound holds on `P`, the MIR inequality holds on the
upper split branch at threshold `⌊β⌋`. -/
private lemma mirInequalityValidOnUpperBranch
    {P : Set (Fin n → ℝ)}
    {π : Fin n → ℤ}
    {c : Fin n → ℝ}
    {γ β : ℝ}
    {y : Fin n → ℝ}
    (hvalid : ∀ z : Fin n → ℝ, z ∈ P →
      Int.realDotProduct π z - (γ - c ⬝ᵥ z) ≤ β)
    (hy : y ∈ split_branch_upper P π (⌊β⌋)) :
    (fun i : Fin n ↦ (π i : ℝ) + c i / (1 - Int.fract β)) ⬝ᵥ y ≤
      (⌊β⌋ : ℝ) + γ / (1 - Int.fract β) := by
  rcases (mem_split_branch_upper_iff.mp hy) with ⟨hyP, hyUpper⟩
  have hfract_nonneg : 0 ≤ Int.fract β := Int.fract_nonneg β
  have hden_pos : 0 < 1 - Int.fract β := by
    linarith [Int.fract_lt_one β]
  have hbase :
      Int.realDotProduct π y + c ⬝ᵥ y ≤ (⌊β⌋ : ℝ) + Int.fract β + γ := by
    have hvalid' := hvalid y hyP
    rw [← Int.floor_add_fract β] at hvalid'
    -- Put the source MIR inequality into the `⌊β⌋ + fract β` normal form.
    linarith
  have hfract_gap :
      Int.fract β ≤ Int.fract β * (Int.realDotProduct π y - (⌊β⌋ : ℝ)) := by
    have hupper_gap : 1 ≤ Int.realDotProduct π y - (⌊β⌋ : ℝ) := by
      linarith
    simpa using mul_le_mul_of_nonneg_left hupper_gap hfract_nonneg
  have hscaled :
      (1 - Int.fract β) * Int.realDotProduct π y + c ⬝ᵥ y ≤
        (1 - Int.fract β) * (⌊β⌋ : ℝ) + γ := by
    -- On the upper branch, the extra fractional part is absorbed by the gap `Int.realDotProduct π y - ⌊β⌋`.
    nlinarith
  -- Rewrite the MIR left-hand side into a single denominator and divide by the positive factor.
  rw [mirWitnessDot_eq]
  calc
    Int.realDotProduct π y + c ⬝ᵥ y / (1 - Int.fract β) =
        ((1 - Int.fract β) * Int.realDotProduct π y + c ⬝ᵥ y) / (1 - Int.fract β) := by
          field_simp [hden_pos.ne']
    _ ≤ ((1 - Int.fract β) * (⌊β⌋ : ℝ) + γ) / (1 - Int.fract β) := by
          exact div_le_div_of_nonneg_right hscaled hden_pos.le
    _ = (⌊β⌋ : ℝ) + γ / (1 - Int.fract β) := by
          field_simp [hden_pos.ne']

/-- If the aggregated and correction bounds hold on `P`, the MIR inequality is
valid on the split hull with normal `π` and threshold `⌊β⌋`. -/
lemma mirInequalityValidOnSplitHull
    {P : Set (Fin n → ℝ)}
    {π : Fin n → ℤ}
    {c : Fin n → ℝ}
    {γ β : ℝ}
    {x : Fin n → ℝ}
    (hvalid : ∀ y : Fin n → ℝ, y ∈ P →
      Int.realDotProduct π y - (γ - c ⬝ᵥ y) ≤ β)
    (hc : ∀ y : Fin n → ℝ, y ∈ P → c ⬝ᵥ y ≤ γ)
    (hx : x ∈ P^(π, ⌊β⌋)) :
    (fun i : Fin n ↦ (π i : ℝ) + c i / (1 - Int.fract β)) ⬝ᵥ x ≤
      (⌊β⌋ : ℝ) + γ / (1 - Int.fract β) := by
  let α : Fin n → ℝ := fun i : Fin n ↦ (π i : ℝ) + c i / (1 - Int.fract β)
  let δ : ℝ := (⌊β⌋ : ℝ) + γ / (1 - Int.fract β)
  have hvalid_union :
      is_valid_inequality
        (split_branch_lower P π (⌊β⌋) ∪ split_branch_upper P π (⌊β⌋))
        α δ := by
    rw [is_valid_inequality_iff]
    intro y hy
    rcases hy with hy | hy
    · exact mirInequalityValidOnLowerBranch hc hy
    · exact mirInequalityValidOnUpperBranch hvalid hy
  have hvalid_hull : is_valid_inequality (P^(π, ⌊β⌋)) α δ := by
    -- Lift validity on the union of the two branches to the convex hull.
    simpa [α, δ, split_hull] using
      (is_valid_inequality_convexHull_iff
        (S := split_branch_lower P π (⌊β⌋) ∪ split_branch_upper P π (⌊β⌋))
        (α := α) (β := δ)).2 hvalid_union
  exact is_valid_inequality_iff.mp hvalid_hull hx

/-- A basic split multiplier with `s.π0 < u ⬝ᵥ b < s.π0 + 1` gives an MIR
inequality on the feasible region using the same split normal and the negative part of `u`. -/
lemma basicSplitCutIsMir
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin n))
    (s : Split I.toFinite.toFinset)
    (u : Fin m → ℝ)
    (huBasic : u ∈ basic_row_multiplier_set A s.π)
    (_hub_left : (s.π0 : ℝ) < u ⬝ᵥ b)
    (_hub_right : u ⬝ᵥ b < (s.π0 : ℝ) + 1) :
    is_mixed_integer_rounding_inequality I (primal_feasible_region A b)
      (fun i : Fin n ↦
        (s.π i : ℝ) + ((row_multiplier_neg u) ᵥ* A) i / (1 - Int.fract (u ⬝ᵥ b)))
      ((⌊u ⬝ᵥ b⌋ : ℝ) + (row_multiplier_neg u ⬝ᵥ b) / (1 - Int.fract (u ⬝ᵥ b))) := by
  rcases (mem_basic_row_multiplier_set_iff A s.π u).mp huBasic with ⟨huπ, _⟩
  refine ⟨s.π, (row_multiplier_neg u) ᵥ* A, row_multiplier_neg u ⬝ᵥ b, u ⬝ᵥ b, ?_, ?_, ?_, rfl, rfl⟩
  · intro j hj
    have hj' : j ∉ I.toFinite.toFinset := by
      simpa using hj
    exact s.coeff_eq_zero_of_not_mem hj'
  · intro x hxP
    have hsplit :
        Int.realDotProduct s.π x = u ⬝ᵥ (A *ᵥ x) := by
      rw [Int.realDotProduct, ← huπ, Matrix.dotProduct_mulVec]
    have hnegAx :
        ((row_multiplier_neg u) ᵥ* A) ⬝ᵥ x =
          row_multiplier_neg u ⬝ᵥ (A *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec]
    have hpos_nonneg : 0 ≤ row_multiplier_pos u := by
      intro i
      simp [row_multiplier_pos]
    have hpos_le :
        row_multiplier_pos u ⬝ᵥ (A *ᵥ x) ≤ row_multiplier_pos u ⬝ᵥ b := by
      exact dotProduct_le_dotProduct_of_nonneg_left hxP hpos_nonneg
    have hbeta :
        row_multiplier_pos u ⬝ᵥ b - row_multiplier_neg u ⬝ᵥ b = u ⬝ᵥ b := by
      calc
        row_multiplier_pos u ⬝ᵥ b - row_multiplier_neg u ⬝ᵥ b =
            (row_multiplier_pos u - row_multiplier_neg u) ⬝ᵥ b := by
              rw [sub_dotProduct]
        _ = u ⬝ᵥ b := by
              rw [row_multiplier_pos_sub_neg_eq]
    have hdecomp :
        u ⬝ᵥ (A *ᵥ x) =
          row_multiplier_pos u ⬝ᵥ (A *ᵥ x) -
            row_multiplier_neg u ⬝ᵥ (A *ᵥ x) := by
      calc
        u ⬝ᵥ (A *ᵥ x) = (row_multiplier_pos u - row_multiplier_neg u) ⬝ᵥ (A *ᵥ x) := by
          rw [row_multiplier_pos_sub_neg_eq]
        _ = row_multiplier_pos u ⬝ᵥ (A *ᵥ x) -
              row_multiplier_neg u ⬝ᵥ (A *ᵥ x) := by
          rw [sub_dotProduct]
    -- Rewrite the MIR witness inequality into the positive-part row bound on `A x`.
    calc
      Int.realDotProduct s.π x - (row_multiplier_neg u ⬝ᵥ b - ((row_multiplier_neg u) ᵥ* A) ⬝ᵥ x)
          = row_multiplier_pos u ⬝ᵥ (A *ᵥ x) - row_multiplier_neg u ⬝ᵥ b := by
              rw [hsplit, hnegAx, hdecomp]
              ring
      _ ≤ row_multiplier_pos u ⬝ᵥ b - row_multiplier_neg u ⬝ᵥ b := by
            exact sub_le_sub_right hpos_le _
      _ = u ⬝ᵥ b := hbeta
  · intro x hxP
    have hneg_nonneg : 0 ≤ row_multiplier_neg u := by
      intro i
      simp [row_multiplier_neg]
    have hneg_le :
        row_multiplier_neg u ⬝ᵥ (A *ᵥ x) ≤ row_multiplier_neg u ⬝ᵥ b := by
      exact dotProduct_le_dotProduct_of_nonneg_left hxP hneg_nonneg
    -- The correction row is nonnegative, so feasibility of `A x ≤ b` bounds it by `γ`.
    simpa [Matrix.dotProduct_mulVec] using hneg_le

/-- For any set `P` and integer-coordinate set `I`, every point of the split closure
satisfies all MIR inequalities. The zero-normal MIR case follows from ambient membership. -/
theorem indexedSplitClosure_subset_mirClosure
    (I : Set (Fin n)) (P : Set (Fin n → ℝ)) :
    IntegerCoordinateSet.splitClosure I P ⊆ mixed_integer_rounding_closure I P := by
  intro x hx
  rcases (IntegerCoordinateSet.mem_splitClosure_iff I P x).mp hx with ⟨hxP, hxSplit⟩
  refine (mem_mixed_integer_rounding_closure_iff I P x).2 ?_
  refine ⟨hxP, ?_⟩
  intro a δ hMir
  rcases hMir with ⟨π, c, γ, β, hsupport, hvalid, hc, ha, hδ⟩
  by_cases hπ : π = 0
  · -- For a zero normal, ambient membership suffices to use one of the two branches.
    subst hπ
    rw [ha, hδ]
    by_cases hfloor : 0 ≤ Int.floor β
    · have hxLower :
          x ∈ split_branch_lower P 0 (⌊β⌋) := by
        refine (mem_split_branch_lower_iff).2 ⟨hxP, ?_⟩
        simpa [Int.realDotProduct] using hfloor
      exact mirInequalityValidOnLowerBranch hc hxLower
    · have hupper_int : Int.floor β + 1 ≤ 0 := by
        exact Int.add_one_le_iff.mpr (lt_of_not_ge hfloor)
      have hxUpper :
          x ∈ split_branch_upper P 0 (⌊β⌋) := by
        refine (mem_split_branch_upper_iff).2 ⟨hxP, ?_⟩
        have hupper_real : (⌊β⌋ : ℝ) + 1 ≤ (0 : ℝ) := by
          exact_mod_cast hupper_int
        simpa [Int.realDotProduct] using hupper_real
      exact mirInequalityValidOnUpperBranch hvalid hxUpper
  · let s : Split I.toFinite.toFinset := {
        π := π
        π0 := Int.floor β
        nonzero := hπ
        zero_on_continuous := by
          intro j hj
          exact hsupport j (by simpa using hj) }
    have hxHull : x ∈ P^(s.π, s.π0) := by
      exact hxSplit s
    -- The supported nonzero case is exactly the split-hull validity bridge.
    rw [ha, hδ]
    exact mirInequalityValidOnSplitHull hvalid hc hxHull

/-- The matrix split closure of `A x ≤ b` satisfies every mixed integer rounding
inequality for the same integer coordinates. -/
lemma splitClosure_subset_mixedIntegerRoundingClosure
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin n)) :
    splitClosure A b I.toFinite.toFinset ⊆ mixed_integer_rounding_closure I (primal_feasible_region A b) := by
  rw [← IntegerCoordinateSet.splitClosure_primal_feasible_region A b I]
  exact indexedSplitClosure_subset_mirClosure I (primal_feasible_region A b)

/-- For a basic split multiplier whose right-hand side lies strictly between
the split thresholds, the MIR bound implies the weighted slack inequality with weights
`1 - Int.fract (u ⬝ᵥ b)` and `Int.fract (u ⬝ᵥ b)`. -/
private lemma weightedSlackBound_ofMirBound
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin n))
    (s : Split I.toFinite.toFinset)
    (u : Fin m → ℝ)
    (huBasic : u ∈ basic_row_multiplier_set A s.π)
    (hub_left : (s.π0 : ℝ) < u ⬝ᵥ b)
    (hub_right : u ⬝ᵥ b < (s.π0 : ℝ) + 1)
    {x : Fin n → ℝ}
    (_hxP : x ∈ primal_feasible_region A b)
    (hMir :
      (fun i : Fin n ↦
        (s.π i : ℝ) + ((row_multiplier_neg u) ᵥ* A) i / (1 - Int.fract (u ⬝ᵥ b))) ⬝ᵥ x ≤
        (⌊u ⬝ᵥ b⌋ : ℝ) + (row_multiplier_neg u ⬝ᵥ b) / (1 - Int.fract (u ⬝ᵥ b))) :
    Int.fract (u ⬝ᵥ b) * (1 - Int.fract (u ⬝ᵥ b)) ≤
      (1 - Int.fract (u ⬝ᵥ b)) * (row_multiplier_pos u ⬝ᵥ (b - A *ᵥ x)) +
        Int.fract (u ⬝ᵥ b) * (row_multiplier_neg u ⬝ᵥ (b - A *ᵥ x)) := by
  rcases (mem_basic_row_multiplier_set_iff A s.π u).mp huBasic with ⟨huπ, _⟩
  let f : ℝ := Int.fract (u ⬝ᵥ b)
  let s1 : ℝ := row_multiplier_pos u ⬝ᵥ (b - A *ᵥ x)
  let s2 : ℝ := row_multiplier_neg u ⬝ᵥ (b - A *ᵥ x)
  have hfloor : Int.floor (u ⬝ᵥ b) = s.π0 := by
    refine Int.floor_eq_iff.mpr ?_
    constructor <;> linarith
  have hf_lt_one : f < 1 := by
    dsimp [f]
    exact Int.fract_lt_one _
  have hOneSubPos : 0 < 1 - f := by
    linarith
  have hub_decomp : u ⬝ᵥ b = (s.π0 : ℝ) + f := by
    calc
      u ⬝ᵥ b = (⌊u ⬝ᵥ b⌋ : ℝ) + Int.fract (u ⬝ᵥ b) := by
        exact (Int.floor_add_fract (u ⬝ᵥ b)).symm
      _ = (s.π0 : ℝ) + Int.fract (u ⬝ᵥ b) := by
        rw [hfloor]
      _ = (s.π0 : ℝ) + f := by
        rfl
  have hMir' :
      Int.realDotProduct s.π x + row_multiplier_neg u ⬝ᵥ (A *ᵥ x) / (1 - f) ≤
        (s.π0 : ℝ) + row_multiplier_neg u ⬝ᵥ b / (1 - f) := by
    have hnegAx :
        ((row_multiplier_neg u) ᵥ* A) ⬝ᵥ x =
          row_multiplier_neg u ⬝ᵥ (A *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec]
    dsimp [f] at hMir ⊢
    rw [mirWitnessDot_eq, hnegAx] at hMir
    simpa [hfloor] using hMir
  have hnegSlack :
      row_multiplier_neg u ⬝ᵥ b =
        s2 + row_multiplier_neg u ⬝ᵥ (A *ᵥ x) := by
    dsimp [s2]
    rw [dotProduct_sub]
    ring
  have hbranch :
      Int.realDotProduct s.π x - (s.π0 : ℝ) ≤ s2 / (1 - f) := by
    have hMir'' :
        Int.realDotProduct s.π x + row_multiplier_neg u ⬝ᵥ (A *ᵥ x) / (1 - f) ≤
          (s.π0 : ℝ) + s2 / (1 - f) +
            row_multiplier_neg u ⬝ᵥ (A *ᵥ x) / (1 - f) := by
      rw [hnegSlack, add_div] at hMir'
      simpa [add_assoc, add_left_comm, add_comm] using hMir'
    -- Move the shared correction term to the other side so only the slack numerator remains.
    linarith
  have hscaled :
      (Int.realDotProduct s.π x - (s.π0 : ℝ)) * (1 - f) ≤ s2 := by
    exact (le_div_iff₀ hOneSubPos).mp hbranch
  have hgap_eq : s1 - s2 = u ⬝ᵥ b - Int.realDotProduct s.π x := by
    simpa [s1, s2] using splitCutRowSlackGap_eq_rhsGap A b u s.π huπ x
  have hsplit_eq : Int.realDotProduct s.π x - (s.π0 : ℝ) = f - s1 + s2 := by
    linarith [hgap_eq, hub_decomp]
  have hweighted : f * (1 - f) ≤ (1 - f) * s1 + f * s2 := by
    rw [hsplit_eq] at hscaled
    -- Expanding the scaled branch inequality produces the weighted slack numerator inequality.
    nlinarith
  simpa [f, s1, s2] using hweighted

/-- At a feasible point, the MIR bound for a basic multiplier with
`s.π0 < u ⬝ᵥ b < s.π0 + 1` implies the normalized split-cut bound `1 ≤ split_cut_value A b u s.π0 x`. -/
lemma splitCutValueGeOneOfMirBound
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin n))
    (s : Split I.toFinite.toFinset)
    (u : Fin m → ℝ)
    (huBasic : u ∈ basic_row_multiplier_set A s.π)
    (hub_left : (s.π0 : ℝ) < u ⬝ᵥ b)
    (hub_right : u ⬝ᵥ b < (s.π0 : ℝ) + 1)
    {x : Fin n → ℝ}
    (hxP : x ∈ primal_feasible_region A b)
    (hMir :
      (fun i : Fin n ↦
        (s.π i : ℝ) + ((row_multiplier_neg u) ᵥ* A) i / (1 - Int.fract (u ⬝ᵥ b))) ⬝ᵥ x ≤
        (⌊u ⬝ᵥ b⌋ : ℝ) + (row_multiplier_neg u ⬝ᵥ b) / (1 - Int.fract (u ⬝ᵥ b))) :
    1 ≤ split_cut_value A b u s.π0 x := by
  let f : ℝ := Int.fract (u ⬝ᵥ b)
  let s1 : ℝ := row_multiplier_pos u ⬝ᵥ (b - A *ᵥ x)
  let s2 : ℝ := row_multiplier_neg u ⬝ᵥ (b - A *ᵥ x)
  have hweighted :=
    weightedSlackBound_ofMirBound A b I s u huBasic hub_left hub_right hxP hMir
  have hfloor : Int.floor (u ⬝ᵥ b) = s.π0 := by
    refine Int.floor_eq_iff.mpr ?_
    constructor <;> linarith
  have hub_decomp : u ⬝ᵥ b = (s.π0 : ℝ) + f := by
    calc
      u ⬝ᵥ b = (⌊u ⬝ᵥ b⌋ : ℝ) + Int.fract (u ⬝ᵥ b) := by
        exact (Int.floor_add_fract (u ⬝ᵥ b)).symm
      _ = (s.π0 : ℝ) + Int.fract (u ⬝ᵥ b) := by
        rw [hfloor]
      _ = (s.π0 : ℝ) + f := by
        rfl
  have hf_pos : 0 < f := by
    linarith [hub_decomp]
  have hOneSubPos : 0 < 1 - f := by
    linarith [hub_decomp]
  have hcut :
      split_cut_value A b u s.π0 x = s1 / f + s2 / (1 - f) := by
    have hden1 : u ⬝ᵥ b - (s.π0 : ℝ) = f := by
      linarith [hub_decomp]
    have hden2 : (s.π0 : ℝ) + 1 - u ⬝ᵥ b = 1 - f := by
      linarith [hub_decomp]
    -- Rewrite the split cut only after the numerator inequality is in hand.
    simpa [s1, s2] using (show split_cut_value A b u s.π0 x = s1 / f + s2 / (1 - f) by
      rw [split_cut_value, hden1, hden2])
  have hrepr :
      s1 / f + s2 / (1 - f) = ((1 - f) * s1 + f * s2) / (f * (1 - f)) := by
    field_simp [hf_pos.ne', hOneSubPos.ne']
  rw [hcut, hrepr]
  exact (le_div_iff₀ (mul_pos hf_pos hOneSubPos)).2 (by simpa [f, s1, s2] using hweighted)

/-- Every point of the MIR closure of `A x ≤ b` satisfies all basic
split cuts for the same integer coordinates and hence belongs to the matrix split closure. -/
lemma mirClosureSubsetSplitClosure
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin n)) :
    mixed_integer_rounding_closure I (primal_feasible_region A b) ⊆ splitClosure A b I.toFinite.toFinset := by
  intro x hx
  rcases (mem_mixed_integer_rounding_closure_iff I (primal_feasible_region A b) x).mp hx with
    ⟨hxP, hxMir⟩
  refine (mem_splitClosure_iff A b I.toFinite.toFinset x).2 ⟨hxP, ?_⟩
  intro s
  rw [split_polyhedron_eq_basic_split_cut_system A b s]
  refine (mem_basic_split_cut_system_iff A b s.π s.π0 x).2 ⟨hxP, ?_⟩
  intro u huBasic hub_left hub_right
  have hMirBound :
      (fun i : Fin n ↦
        (s.π i : ℝ) + ((row_multiplier_neg u) ᵥ* A) i / (1 - Int.fract (u ⬝ᵥ b))) ⬝ᵥ x ≤
        (⌊u ⬝ᵥ b⌋ : ℝ) + (row_multiplier_neg u ⬝ᵥ b) / (1 - Int.fract (u ⬝ᵥ b)) :=
    hxMir _ _ (basicSplitCutIsMir A b I s u huBasic hub_left hub_right)
  -- Feed the packaged MIR witness through the arithmetic bridge to recover the split cut.
  exact splitCutValueGeOneOfMirBound A b I s u huBasic hub_left hub_right hxP hMirBound

/-- On the polyhedron `P = {x | A *ᵥ x ≤ b}`, the mixed integer rounding closure
relative to `I` equals the matrix split closure for the corresponding finite set. -/
theorem mirClosure_eq_splitClosure
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin n)) :
    mixed_integer_rounding_closure I (primal_feasible_region A b) =
      splitClosure A b I.toFinite.toFinset := by
  exact Set.Subset.antisymm
    (mirClosureSubsetSplitClosure A b I)
    (splitClosure_subset_mixedIntegerRoundingClosure A b I)

/-- On the polyhedron `P = {x | A *ᵥ x ≤ b}`, the mixed integer rounding closure
and the set-indexed split closure agree for the same integer coordinates `I`. -/
theorem mirClosure_eq_indexedSplitClosure
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin n)) :
    mixed_integer_rounding_closure I (primal_feasible_region A b) =
      IntegerCoordinateSet.splitClosure I (primal_feasible_region A b) := by
  rw [IntegerCoordinateSet.splitClosure_primal_feasible_region]
  exact mirClosure_eq_splitClosure A b I
