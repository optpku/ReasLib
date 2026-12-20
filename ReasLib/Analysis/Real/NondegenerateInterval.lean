/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Tactic.Linarith

/-!
# Bounded nondegenerate real intervals

`Real.IsNondegenerateInterval` describes open, closed, and half-open
bounded intervals whose endpoints are strictly ordered. The chosen
endpoints determine the length and a closed enlargement that moves
each endpoint outward by `ρ` times the length for nonnegative `ρ`.
Every such interval has nonempty interior, and the distance between
any two of its points is bounded by its length.
-/

@[expose] public section

namespace Real

/-- A genuine nondegenerate interval in `ℝ`, encoded as one of the standard bounded interval
shapes with strict endpoints. -/
def IsNondegenerateInterval (U : Set ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧
    (U = Set.Icc a b ∨ U = Set.Ioc a b ∨ U = Set.Ico a b ∨ U = Set.Ioo a b)

namespace IsNondegenerateInterval

/-- The left endpoint extracted from a nondegenerate
interval witness. -/
noncomputable def leftEndpoint (U : Set ℝ) (hU : IsNondegenerateInterval U) : ℝ :=
  Classical.choose hU

/-- The right endpoint extracted from a nondegenerate
interval witness. -/
noncomputable def rightEndpoint (U : Set ℝ) (hU : IsNondegenerateInterval U) : ℝ :=
  Classical.choose (Classical.choose_spec hU)

/-- The geometric length of a nondegenerate interval. -/
noncomputable def length (U : Set ℝ) (hU : IsNondegenerateInterval U) : ℝ :=
  rightEndpoint U hU - leftEndpoint U hU

/-- The fixed `ρ`-enlargement of a nondegenerate interval. -/
noncomputable def expansion (U : Set ℝ) (hU : IsNondegenerateInterval U) (ρ : ℝ) : Set ℝ :=
  Set.Icc (leftEndpoint U hU - ρ * length U hU)
    (rightEndpoint U hU + ρ * length U hU)

/-- The extracted endpoints satisfy the expected strict inequality. -/
lemma leftEndpoint_lt_rightEndpoint (U : Set ℝ) (hU : IsNondegenerateInterval U) :
    leftEndpoint U hU < rightEndpoint U hU :=
  (Classical.choose_spec (Classical.choose_spec hU)).1

/-- The interval is one of the four standard bounded shapes with the
extracted endpoints. -/
lemma shape (U : Set ℝ) (hU : IsNondegenerateInterval U) :
    U = Set.Icc (leftEndpoint U hU) (rightEndpoint U hU) ∨
      U = Set.Ioc (leftEndpoint U hU) (rightEndpoint U hU) ∨
      U = Set.Ico (leftEndpoint U hU) (rightEndpoint U hU) ∨
      U = Set.Ioo (leftEndpoint U hU) (rightEndpoint U hU) :=
  (Classical.choose_spec (Classical.choose_spec hU)).2

/-- Every point of a nondegenerate interval lies between the extracted
endpoints. -/
lemma endpoint_bounds {U : Set ℝ} (hU : IsNondegenerateInterval U) {x : ℝ} (hx : x ∈ U) :
    leftEndpoint U hU ≤ x ∧ x ≤ rightEndpoint U hU := by
  -- after reducing to one of the four standard shapes, membership already encodes
  -- the endpoint inequalities.
  rcases shape U hU with h | h | h | h
  · rw [h] at hx
    simpa using hx
  · rw [h] at hx
    exact ⟨hx.1.le, hx.2⟩
  · rw [h] at hx
    exact ⟨hx.1, hx.2.le⟩
  · rw [h] at hx
    exact ⟨hx.1.le, hx.2.le⟩

/-- Nondegenerate intervals have nonempty interior. -/
lemma interior_nonempty {U : Set ℝ} (hU : IsNondegenerateInterval U) :
    (interior U).Nonempty := by
  -- each standard interval shape contains the open interval between its endpoints.
  rcases shape U hU with h | h | h | h
  · rw [h, interior_Icc]
    exact Set.nonempty_Ioo.mpr (leftEndpoint_lt_rightEndpoint U hU)
  · rw [h, interior_Ioc]
    exact Set.nonempty_Ioo.mpr (leftEndpoint_lt_rightEndpoint U hU)
  · rw [h, interior_Ico]
    exact Set.nonempty_Ioo.mpr (leftEndpoint_lt_rightEndpoint U hU)
  · rw [h, interior_Ioo]
    exact Set.nonempty_Ioo.mpr (leftEndpoint_lt_rightEndpoint U hU)

/-- Nondegenerate intervals are nonempty. -/
lemma nonempty {U : Set ℝ} (hU : IsNondegenerateInterval U) :
    U.Nonempty := by
  -- the midpoint belongs to each standard interval shape when the endpoints are
  -- strictly ordered.
  rcases hU with ⟨a, b, hab, hU | hU | hU | hU⟩ <;> subst U
  · refine ⟨(a + b) / 2, ?_⟩
    constructor <;> linarith
  · refine ⟨(a + b) / 2, ?_⟩
    constructor <;> linarith
  · refine ⟨(a + b) / 2, ?_⟩
    constructor <;> linarith
  · refine ⟨(a + b) / 2, ?_⟩
    constructor <;> linarith

/-- Every element of a nondegenerate interval stays within one length
of any other point of the same interval. -/
lemma abs_sub_le_length {U : Set ℝ} (hU : IsNondegenerateInterval U)
    {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    |x - y| ≤ length U hU := by
  -- both points lie between the extracted endpoints, so their distance is bounded
  -- by the total interval length.
  obtain ⟨hxL, hxR⟩ := endpoint_bounds hU hx
  obtain ⟨hyL, hyR⟩ := endpoint_bounds hU hy
  simpa [length] using
    abs_sub_le_of_le_of_le hxL hxR hyL hyR

end IsNondegenerateInterval

end Real
