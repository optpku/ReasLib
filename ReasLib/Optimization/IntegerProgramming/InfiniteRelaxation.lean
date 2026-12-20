/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Convex.Extreme
public import ReasLib.Optimization.MixedInteger
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pure integer infinite relaxation and its valid and minimal coefficient functions. -/

public section

variable {q : ℕ}

open scoped IntegerVectorNotation

/-- The shifted weighted vector sum associated to a finitely supported integer family. -/
@[expose] def pure_integer_balance (f : Fin q → ℝ) (x : (Fin q → ℝ) →₀ ℤ) : Fin q → ℝ :=
  f + x.sum (fun r n ↦ (n : ℝ) • r)

/-- `pure_integer_balance f x` is the coordinatewise sum `f_i + ∑_r x_r r_i`. -/
@[simp] theorem pure_integer_balance_apply (f : Fin q → ℝ) (x : (Fin q → ℝ) →₀ ℤ) (i : Fin q) :
    pure_integer_balance f x i = f i + x.sum (fun r n ↦ (n : ℝ) * r i) := by
  rw [pure_integer_balance, Pi.add_apply, Finsupp.sum_apply']
  simp [Pi.smul_apply, smul_eq_mul]

/-- A finitely supported family is feasible for the pure integer infinite relaxation when it is
coordinatewise nonnegative and its shifted weighted sum lies in the integer lattice. -/
class pure_integer_feasible_point (f : Fin q → ℝ) (x : (Fin q → ℝ) →₀ ℤ) : Prop where
  /-- A feasible family is coordinatewise nonnegative. -/
  nonneg : ∀ r, 0 ≤ x r
  /-- The shifted weighted sum belongs to the integer lattice. -/
  lattice_mem : pure_integer_balance f x ∈ ℤ^q

namespace pure_integer_feasible_point

/-- A feasible point has lattice-valued shifted balance in the canonical vector form. -/
theorem balance_mem_integerVectors {f : Fin q → ℝ} {x : (Fin q → ℝ) →₀ ℤ}
    (hx : pure_integer_feasible_point f x) :
    pure_integer_balance f x ∈ ℤ^q :=
  hx.lattice_mem

end pure_integer_feasible_point

/-- The pure integer infinite relaxation consists of finitely supported integer assignments
with nonnegative coefficients and shifted balance in the integer lattice. -/
@[expose] def pure_integer_feasible_set (f : Fin q → ℝ) : Set ((Fin q → ℝ) →₀ ℤ) :=
  pure_integer_feasible_point f

/-- An assignment is feasible exactly when its coefficients are nonnegative and its shifted
balance is in the integer lattice. -/
theorem mem_pure_integer_feasible_set_iff {f : Fin q → ℝ} {x : (Fin q → ℝ) →₀ ℤ} :
    x ∈ pure_integer_feasible_set f ↔
      (∀ r, 0 ≤ x r) ∧
        pure_integer_balance f x ∈ ℤ^q := by
  constructor
  · intro hx
    exact ⟨hx.nonneg, hx.lattice_mem⟩
  · rintro ⟨h_nonneg, h_lattice⟩
    exact ⟨h_nonneg, h_lattice⟩

/-- The singleton assignment with coefficient one at the negative shift is feasible because
its shifted balance is zero. -/
theorem single_neg_f_mem_pure_integer_feasible_set (f : Fin q → ℝ) :
    Finsupp.single (-f) (1 : ℤ) ∈ pure_integer_feasible_set f := by
  rw [mem_pure_integer_feasible_set_iff]
  constructor
  · -- The singleton assignment is coordinatewise nonnegative.
    intro s
    by_cases hs : s = -f
    · simp [hs]
    · simp [hs]
  · -- The singleton contribution cancels the shift `f`, so the balance is the zero vector.
    refine (mem_integerVectors_iff).2 ?_
    refine ⟨0, ?_⟩
    funext i
    simp [pure_integer_balance]

/-- The sum of the singleton assignments with coefficient one at each of `r` and `-f - r`
is feasible. It has shifted balance zero and gives coefficient two if the indices coincide. -/
theorem pair_mem_pure_integer_feasible_set (f r : Fin q → ℝ) :
    Finsupp.single r (1 : ℤ) + Finsupp.single (-f - r) (1 : ℤ) ∈ pure_integer_feasible_set f := by
  rw [mem_pure_integer_feasible_set_iff]
  constructor
  · -- Each coordinate is a sum of two nonnegative singleton coefficients.
    intro s
    have hleft : 0 ≤ Finsupp.single r (1 : ℤ) s := by
      by_cases hs : s = r
      · simp [hs]
      · simp [hs]
    have hright : 0 ≤ Finsupp.single (-f - r) (1 : ℤ) s := by
      by_cases hs : s = -f - r
      · simp [hs]
      · simp [hs]
    simpa using add_nonneg hleft hright
  · -- The two chosen support points sum to `-f`, so the shifted balance is again zero.
    refine (mem_integerVectors_iff).2 ?_
    refine ⟨0, ?_⟩
    funext i
    rw [pure_integer_balance_apply, Finsupp.sum_add_index]
    · simp
    · simp
    · intro a ha b₁ b₂
      simp [Int.cast_add, add_mul]

/-- A valid function for the pure integer infinite relaxation is pointwise nonnegative, and
its weighted sum against every feasible assignment is at least one. -/
class pure_integer_valid_function (f : Fin q → ℝ) (π : (Fin q → ℝ) → ℝ) : Prop where
  /-- A valid function is pointwise nonnegative. -/
  nonneg : ∀ r, 0 ≤ π r
  /-- A valid function satisfies the defining inequality on every feasible point. -/
  one_le_sum : ∀ ⦃x : (Fin q → ℝ) →₀ ℤ⦄, x ∈ pure_integer_feasible_set f →
    1 ≤ x.sum (fun r n ↦ (n : ℝ) * π r)

/-- A valid function satisfies the defining inequality on every feasible point. -/
theorem pure_integer_valid_function_one_le_sum {f : Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ} (hπ : pure_integer_valid_function f π)
    {x : (Fin q → ℝ) →₀ ℤ} (hx : x ∈ pure_integer_feasible_set f) :
    1 ≤ x.sum (fun r n ↦ (n : ℝ) * π r) :=
  hπ.one_le_sum hx

/-- A valid function is minimal when every valid function below it pointwise equals it. -/
class pure_integer_minimal_valid_function (f : Fin q → ℝ) (π : (Fin q → ℝ) → ℝ)
    : Prop extends pure_integer_valid_function f π where
  /-- Pointwise domination by another valid function forces equality. -/
  eq_of_le : ∀ ⦃π' : (Fin q → ℝ) → ℝ⦄, pure_integer_valid_function f π' →
    (∀ r, π' r ≤ π r) → π' = π

/-- A minimal valid function is valid. -/
theorem pure_integer_minimal_valid_function_to_valid_function {f : Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ} [hπ : pure_integer_minimal_valid_function f π] :
    pure_integer_valid_function f π :=
  inferInstance

/-- A valid function bounded above pointwise by a minimal valid function equals it. -/
theorem pure_integer_minimal_valid_function_eq_of_le {f : Fin q → ℝ}
    {π π' : (Fin q → ℝ) → ℝ} (hπ : pure_integer_minimal_valid_function f π)
    (hπ' : pure_integer_valid_function f π') (hle : ∀ r, π' r ≤ π r) :
    π' = π :=
  hπ.eq_of_le hπ' hle

/-- Two coefficient functions that agree on the support of an integer assignment give the
same weighted sum against that assignment. -/
lemma intAssignment_sum_eq_of_eq_on_support {x : (Fin q → ℝ) →₀ ℤ} {ρ π : (Fin q → ℝ) → ℝ}
    (h_eq : ∀ s ∈ x.support, ρ s = π s) :
    x.sum (fun s n ↦ (n : ℝ) * ρ s) = x.sum (fun s n ↦ (n : ℝ) * π s) := by
  rw [Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl (fun s hs ↦ by rw [h_eq s hs])

/-- For a nonnegative integer assignment and a nonnegative coefficient function, the weighted
sum is at least one if the term at a support index is at least one. -/
lemma one_le_intAssignment_sum_of_one_le_term {x : (Fin q → ℝ) →₀ ℤ} {ρ : (Fin q → ℝ) → ℝ} {r : Fin q → ℝ}
    (hx_nonneg : ∀ s, 0 ≤ x s) (hρ_nonneg : ∀ s, 0 ≤ ρ s) (hr_mem : r ∈ x.support)
    (hterm : 1 ≤ (x r : ℝ) * ρ r) :
    1 ≤ x.sum (fun s n ↦ (n : ℝ) * ρ s) := by
  have hsum_nonneg : ∀ s ∈ x.support, 0 ≤ (x s : ℝ) * ρ s := by
    intro s hs
    exact mul_nonneg (by exact_mod_cast hx_nonneg s) (hρ_nonneg s)
  calc
    1 ≤ (x r : ℝ) * ρ r := hterm
    _ ≤ x.sum (fun s n ↦ (n : ℝ) * ρ s) := by
      rw [Finsupp.sum]
      exact Finset.single_le_sum hsum_nonneg hr_mem

/-- Lowering the value at `r` to `min (π r) 1` preserves validity for the pure integer
infinite relaxation. -/
lemma pure_integer_valid_function_lower_at_one {f : Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ} (hπ : pure_integer_valid_function f π) (r : Fin q → ℝ) :
    pure_integer_valid_function f (fun s ↦ if s = r then min (π r) 1 else π s) := by
  classical
  let ρ : (Fin q → ℝ) → ℝ := fun s ↦ if s = r then min (π r) 1 else π s
  refine { nonneg := ?_, one_le_sum := ?_ }
  · -- Only the value at `r` changes, and it stays between `0` and `1`.
    intro s
    by_cases hs : s = r
    · simpa [ρ, hs] using le_min (hπ.nonneg r) zero_le_one
    · simpa [ρ, hs] using hπ.nonneg s
  · intro x hx
    have hx_nonneg : ∀ s, 0 ≤ x s := (mem_pure_integer_feasible_set_iff.mp hx).1
    have hρ_nonneg : ∀ s, 0 ≤ ρ s := by
      intro s
      by_cases hs : s = r
      · simpa [ρ, hs] using le_min (hπ.nonneg r) zero_le_one
      · simpa [ρ, hs] using hπ.nonneg s
    by_cases hle : π r ≤ 1
    · -- If `π r ≤ 1`, the lowered function agrees with `π` everywhere.
      have hsum_eq :
          x.sum (fun s n ↦ (n : ℝ) * ρ s) =
            x.sum (fun s n ↦ (n : ℝ) * π s) :=
        intAssignment_sum_eq_of_eq_on_support (x := x) (ρ := ρ) (π := π) <| by
          intro s hs
          by_cases hs_eq : s = r
          · simp [ρ, hs_eq, hle]
          · simp [ρ, hs_eq]
      have hsum_eq' :
          x.sum (fun s n ↦ (n : ℝ) * (if s = r then min (π r) 1 else π s)) =
            x.sum (fun s n ↦ (n : ℝ) * π s) := by
        simpa [ρ] using hsum_eq
      rw [hsum_eq']
      exact pure_integer_valid_function_one_le_sum hπ hx
    · -- Otherwise the changed value is exactly `1`.
      have hlt : 1 < π r := lt_of_not_ge hle
      by_cases hxr : x r = 0
      · -- If `x r = 0`, the modified coefficient is outside the support of `x`.
        have hr_not_mem : r ∉ x.support := by
          simpa [Finsupp.mem_support_iff] using hxr
        have hsum_eq :
            x.sum (fun s n ↦ (n : ℝ) * ρ s) =
              x.sum (fun s n ↦ (n : ℝ) * π s) :=
          intAssignment_sum_eq_of_eq_on_support (x := x) (ρ := ρ) (π := π) <| by
            intro s hs
            by_cases hs_eq : s = r
            · exact False.elim <| hr_not_mem (hs_eq ▸ hs)
            · simp [ρ, hs_eq]
        have hsum_eq' :
            x.sum (fun s n ↦ (n : ℝ) * (if s = r then min (π r) 1 else π s)) =
              x.sum (fun s n ↦ (n : ℝ) * π s) := by
          simpa [ρ] using hsum_eq
        rw [hsum_eq']
        exact pure_integer_valid_function_one_le_sum hπ hx
      · -- If `x r ≠ 0`, then `x r ≥ 1`, so the contribution at `r` already gives the bound.
        have hr_mem : r ∈ x.support := by
          simpa [Finsupp.mem_support_iff] using hxr
        have hxr_pos : 0 < x r := lt_of_le_of_ne (hx_nonneg r) (Ne.symm hxr)
        have hxr_ge_one : (1 : ℤ) ≤ x r := by
          simpa using Int.add_one_le_iff.mpr hxr_pos
        have hxr_ge_one_real : (1 : ℝ) ≤ (x r : ℝ) := by
          exact_mod_cast hxr_ge_one
        have hρr : ρ r = 1 := by
          simp [ρ, min_eq_right (le_of_lt hlt)]
        have hterm : 1 ≤ (x r : ℝ) * ρ r := by
          simpa [hρr] using hxr_ge_one_real
        exact one_le_intAssignment_sum_of_one_le_term
          (x := x) (ρ := ρ) (r := r) hx_nonneg hρ_nonneg hr_mem hterm

/-- Every minimal valid function for the pure integer infinite relaxation is bounded
above pointwise by one. -/
theorem pure_integer_minimal_valid_function_le_one {f : Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ} (hπ : pure_integer_minimal_valid_function f π) (r : Fin q → ℝ) :
    π r ≤ 1 := by
  -- Compare `π` with the valid function obtained by lowering only the value at `r`.
  have hvalid : pure_integer_valid_function f π :=
    { nonneg := hπ.nonneg
      one_le_sum := hπ.one_le_sum }
  have hρ :
      pure_integer_valid_function f (fun s ↦ if s = r then min (π r) 1 else π s) :=
    pure_integer_valid_function_lower_at_one hvalid r
  have hρ_le : ∀ s, (if s = r then min (π r) 1 else π s) ≤ π s := by
    intro s
    by_cases hs : s = r
    · rw [if_pos hs, hs]
      exact min_le_left _ _
    · rw [if_neg hs]
  have hEq :
      (fun s ↦ if s = r then min (π r) 1 else π s) = π :=
    pure_integer_minimal_valid_function_eq_of_le hπ hρ hρ_le
  -- Reading off the equality at `r` gives `π r = min (π r) 1`, hence `π r ≤ 1`.
  calc
    π r = min (π r) 1 := by
      simpa using congrArg (fun ψ ↦ ψ r) hEq.symm
    _ ≤ 1 := min_le_right _ _

/-- Every minimal valid function takes the value one at the negative shift `-f`. -/
theorem pure_integer_minimal_valid_function_neg_f_eq_one {f : Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ} (hπ : pure_integer_minimal_valid_function f π) :
    π (-f) = 1 := by
  have hvalid : pure_integer_valid_function f π :=
    { nonneg := hπ.nonneg
      one_le_sum := hπ.one_le_sum }
  -- Evaluating validity on the singleton feasible point gives the lower bound at `-f`.
  have hone_le : 1 ≤ π (-f) := by
    have hsum :
        (Finsupp.single (-f) (1 : ℤ)).sum (fun r n ↦ (n : ℝ) * π r) = π (-f) := by
      simp
    rw [← hsum]
    exact pure_integer_valid_function_one_le_sum hvalid
      (single_neg_f_mem_pure_integer_feasible_set f)
  have hle_one : π (-f) ≤ 1 := pure_integer_minimal_valid_function_le_one hπ (-f)
  exact le_antisymm hle_one hone_le

/-- For a valid function, the values at `r` and `-f - r` sum to at least one. -/
theorem pure_integer_valid_function_symmetry_lower_bound {f : Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ} (hπ : pure_integer_valid_function f π) (r : Fin q → ℝ) :
    1 ≤ π r + π (-f - r) := by
  -- Apply validity to the sum of the two singleton assignments.
  have hsum :
      (Finsupp.single r (1 : ℤ) + Finsupp.single (-f - r) (1 : ℤ)).sum
          (fun s n ↦ (n : ℝ) * π s) =
        π r + π (-f - r) := by
    rw [Finsupp.sum_add_index]
    · simp
    · simp
    · intro a ha b₁ b₂
      simp [Int.cast_add, add_mul]
  rw [← hsum]
  exact pure_integer_valid_function_one_le_sum hπ
    (pair_mem_pure_integer_feasible_set f r)

/-- The symmetry condition requires the values at `r` and `-f - r` to sum to exactly one
for every `r`. -/
@[expose] def satisfies_symmetry_condition (f : Fin q → ℝ) (π : (Fin q → ℝ) → ℝ) : Prop :=
  ∀ r, π r + π (-f - r) = 1

/-- Symmetry is equivalent to the complementary-pair sum being one at every vector. -/
theorem satisfies_symmetry_condition_iff {f : Fin q → ℝ} {π : (Fin q → ℝ) → ℝ} :
    satisfies_symmetry_condition f π ↔ ∀ r, π r + π (-f - r) = 1 :=
  Iff.rfl

/-- A function on real vectors is integer-periodic if it is invariant under translation
by every coordinatewise cast of an integer vector. -/
@[expose] def integer_periodic_on_rn (π : (Fin q → ℝ) → ℝ) : Prop :=
  ∀ (r : Fin q → ℝ) (w : Fin q → ℤ), π r = π (r + fun i ↦ (w i : ℝ))

/-- Integer periodicity is equivalent to equality of the original and translated values
for every vector and every integer translation. -/
theorem integer_periodic_on_rn_iff {π : (Fin q → ℝ) → ℝ} :
    integer_periodic_on_rn π ↔
      ∀ (r : Fin q → ℝ) (w : Fin q → ℤ), π r = π (r + fun i ↦ (w i : ℝ)) :=
  Iff.rfl

/-- A valid coefficient function for the pure integer infinite relaxation is extreme if every
midpoint representation by valid functions has both endpoints equal to it. -/
class pure_integer_extreme_valid_function (f : Fin q → ℝ) (π : (Fin q → ℝ) → ℝ) :
    Prop extends pure_integer_valid_function f π where
  /-- If `π` is the average of two valid functions, then both of those valid functions are equal
  to `π`. -/
  eq_of_eq_midpoint {π₁ π₂ : (Fin q → ℝ) → ℝ}
      (hπ₁ : pure_integer_valid_function f π₁)
      (hπ₂ : pure_integer_valid_function f π₂)
      (hmid : π = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
      π = π₁ ∧ π = π₂

/-- The set of all valid coefficient functions for the pure integer infinite relaxation at shift `f`. -/
@[expose] def pure_integer_valid_functions (f : Fin q → ℝ) : Set ((Fin q → ℝ) → ℝ) :=
  {π | pure_integer_valid_function f π}

/-- A coefficient function belongs to the valid set at shift `f` exactly when it is valid there. -/
theorem mem_pure_integer_valid_functions_iff {f : Fin q → ℝ} {π : (Fin q → ℝ) → ℝ} :
    π ∈ pure_integer_valid_functions f ↔ pure_integer_valid_function f π :=
  Iff.rfl

/-- For any finitely supported integer assignment, the weighted sum of a linear combination
of coefficient functions is the same linear combination of their weighted sums. -/
theorem pure_integer_sum_combo
    {a b : ℝ} {π₁ π₂ : (Fin q → ℝ) → ℝ} {x : (Fin q → ℝ) →₀ ℤ} :
    x.sum (fun r n ↦ (n : ℝ) * ((a • π₁ + b • π₂) r)) =
      a * x.sum (fun r n ↦ (n : ℝ) * π₁ r) +
        b * x.sum (fun r n ↦ (n : ℝ) * π₂ r) := by
  classical
  -- Expand the pointwise linear combination and factor the finite sum coefficientwise.
  simp_rw [Finsupp.sum, Pi.add_apply, Pi.smul_apply, mul_add]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro r hr
    ring
  · refine Finset.sum_congr rfl ?_
    intro r hr
    ring

/-- For a nonnegative finitely supported integer assignment, the weighted sum is monotone
under pointwise comparison of the coefficient functions. -/
theorem pure_integer_sum_le_of_le
    {x : (Fin q → ℝ) →₀ ℤ} {π₁ π₂ : (Fin q → ℝ) → ℝ}
    (hx : ∀ r, 0 ≤ x r) (hπ : ∀ r, π₁ r ≤ π₂ r) :
    x.sum (fun r n ↦ (n : ℝ) * π₁ r) ≤ x.sum (fun r n ↦ (n : ℝ) * π₂ r) := by
  -- Compare the two finite sums termwise using the nonnegativity of the assignment coefficients.
  refine Finsupp.sum_le_sum ?_
  intro r hr
  exact mul_le_mul_of_nonneg_left (hπ r) (show 0 ≤ (x r : ℝ) by exact_mod_cast hx r)

/-- The set of valid coefficient functions for the pure integer infinite relaxation is convex over ℝ. -/
theorem pure_integer_valid_functions_convex {f : Fin q → ℝ} :
    Convex ℝ (pure_integer_valid_functions f) := by
  rw [convex_iff_add_mem]
  intro π₁ hπ₁ π₂ hπ₂ a b ha hb hab
  rw [mem_pure_integer_valid_functions_iff] at hπ₁ hπ₂ ⊢
  refine
    { nonneg := ?_
      one_le_sum := ?_ }
  · -- Pointwise nonnegativity is preserved by nonnegative convex coefficients.
    intro r
    exact add_nonneg (smul_nonneg ha (hπ₁.nonneg r)) (smul_nonneg hb (hπ₂.nonneg r))
  · -- The defining inequality is linear in the coefficient function.
    intro x hx
    have h₁ : 1 ≤ x.sum (fun r n ↦ (n : ℝ) * π₁ r) :=
      pure_integer_valid_function_one_le_sum hπ₁ hx
    have h₂ : 1 ≤ x.sum (fun r n ↦ (n : ℝ) * π₂ r) :=
      pure_integer_valid_function_one_le_sum hπ₂ hx
    rw [pure_integer_sum_combo]
    nlinarith [h₁, h₂, ha, hb, hab]

namespace ReasLib.Optimization.IntegerProgramming.GomoryGroup

/-- The midpoint of two valid coefficient functions for the same shift is valid. -/
theorem valid_midpoint {f : Fin q → ℝ} {π₁ π₂ : (Fin q → ℝ) → ℝ}
    (hπ₁ : pure_integer_valid_function f π₁)
    (hπ₂ : pure_integer_valid_function f π₂) :
    pure_integer_valid_function f ((1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) := by
  apply mem_pure_integer_valid_functions_iff.mp
  exact (convex_iff_add_mem.mp (pure_integer_valid_functions_convex (f := f)))
    (mem_pure_integer_valid_functions_iff.mpr hπ₁)
    (mem_pure_integer_valid_functions_iff.mpr hπ₂)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)

end ReasLib.Optimization.IntegerProgramming.GomoryGroup

/-- If an extreme valid coefficient function lies in the open segment between two valid
functions, both endpoints equal it. -/
theorem pure_integer_extreme_eq_of_mem_openSegment
    {f : Fin q → ℝ} {π π₁ π₂ : (Fin q → ℝ) → ℝ}
    (hπ : pure_integer_extreme_valid_function f π)
    (hπ₁ : pure_integer_valid_function f π₁)
    (hπ₂ : pure_integer_valid_function f π₂)
    (hseg : π ∈ openSegment ℝ π₁ π₂) :
    π₁ = π ∧ π₂ = π := by
  have hconv := pure_integer_valid_functions_convex (f := f)
  have hπ₁_mem : π₁ ∈ pure_integer_valid_functions f := hπ₁
  have hπ₂_mem : π₂ ∈ pure_integer_valid_functions f := hπ₂
  rcases mem_openSegment_iff_div.mp hseg with ⟨a, b, ha, hb, hrepr⟩
  let α : ℝ := a / (a + b)
  let β : ℝ := b / (a + b)
  have hab : 0 < a + b := add_pos ha hb
  have hαpos : 0 < α := by
    dsimp [α]
    positivity
  have hβpos : 0 < β := by
    dsimp [β]
    positivity
  have hα : 0 ≤ α := le_of_lt hαpos
  have hβ : 0 ≤ β := le_of_lt hβpos
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    rw [← add_div, div_self hab.ne']
  have hrepr' : α • π₁ + β • π₂ = π := by
    simpa [α, β] using hrepr
  have hhalf : (1 / 2 : ℝ) ≤ α ∨ (1 / 2 : ℝ) ≤ β := by
    by_cases hαhalf : (1 / 2 : ℝ) ≤ α
    · exact Or.inl hαhalf
    · right
      linarith
  rcases hhalf with hαhalf | hβhalf
  · let ρ : (Fin q → ℝ) → ℝ := (2 * α - 1) • π₁ + (2 * β) • π₂
    have hρ_mem : ρ ∈ pure_integer_valid_functions f := by
      -- Keep the same owner set by expressing the auxiliary endpoint as another convex
      -- combination of the original valid endpoints.
      refine hconv hπ₁_mem hπ₂_mem ?_ ?_ ?_
      · linarith
      · positivity
      · linarith
    have hρ : pure_integer_valid_function f ρ := by
      rwa [mem_pure_integer_valid_functions_iff] at hρ_mem
    have hmid : π = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • ρ := by
      -- Rewrite the open-segment representation into a midpoint representation.
      ext r
      have hrepr_r := congrArg (fun φ : (Fin q → ℝ) → ℝ => φ r) hrepr'
      dsimp [ρ] at *
      nlinarith
    have hleft : π = π₁ := (hπ.eq_of_eq_midpoint hπ₁ hρ hmid).1
    have hright : π₂ = π := by
      -- Once the left endpoint collapses to `π`, the open segment can only contain `π` if the
      -- right endpoint also collapses.
      have : π ∈ openSegment ℝ π π₂ := by simpa [hleft] using hseg
      exact (left_mem_openSegment_iff.mp this).symm
    exact ⟨hleft.symm, hright⟩
  · let ρ : (Fin q → ℝ) → ℝ := (2 * α) • π₁ + (2 * β - 1) • π₂
    have hρ_mem : ρ ∈ pure_integer_valid_functions f := by
      -- In the complementary case, use `π₂` as the midpoint endpoint and absorb the excess
      -- weight into the first endpoint.
      refine hconv hπ₁_mem hπ₂_mem ?_ ?_ ?_
      · positivity
      · linarith
      · linarith
    have hρ : pure_integer_valid_function f ρ := by
      rwa [mem_pure_integer_valid_functions_iff] at hρ_mem
    have hmid : π = (1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • π₂ := by
      -- Rewrite the same open-segment representation as a midpoint with right endpoint `π₂`.
      ext r
      have hrepr_r := congrArg (fun φ : (Fin q → ℝ) → ℝ => φ r) hrepr'
      dsimp [ρ] at *
      nlinarith
    have hright : π = π₂ := (hπ.eq_of_eq_midpoint hρ hπ₂ hmid).2
    have hleft : π₁ = π := by
      -- Once the right endpoint collapses to `π`, the left endpoint must also collapse.
      have : π ∈ openSegment ℝ π₁ π := by simpa [hright] using hseg
      exact right_mem_openSegment_iff.mp this
    exact ⟨hleft, hright.symm⟩

/-- A coefficient function satisfies the midpoint criterion for extreme validity exactly when
it is an extreme point of the set of valid functions. -/
theorem pure_integer_extreme_valid_function_iff_mem_extremePoints
    {f : Fin q → ℝ} {π : (Fin q → ℝ) → ℝ} :
    pure_integer_extreme_valid_function f π ↔
      π ∈ (pure_integer_valid_functions f).extremePoints ℝ := by
  constructor
  · intro hπ
    rw [mem_extremePoints_iff_left]
    constructor
    · exact mem_pure_integer_valid_functions_iff.mpr
        { nonneg := hπ.nonneg
          one_le_sum := hπ.one_le_sum }
    · -- Reduce an arbitrary open-segment decomposition to the midpoint case built into the
      -- definition of extremality.
      intro π₁ hπ₁ π₂ hπ₂ hseg
      exact (pure_integer_extreme_eq_of_mem_openSegment hπ hπ₁ hπ₂ hseg).1
  · intro hπ
    rw [mem_extremePoints_iff_left] at hπ
    have hvalid : pure_integer_valid_function f π := by
      exact hπ.1
    refine
      { nonneg := hvalid.nonneg
        one_le_sum := hvalid.one_le_sum
        eq_of_eq_midpoint := ?_ }
    intro π₁ π₂ hπ₁ hπ₂ hmid
    -- A midpoint identity produces open-segment membership, so the extreme-point owner property
    -- collapses both midpoint endpoints to `π`.
    have hseg : π ∈ openSegment ℝ π₁ π₂ := by
      have hmidpoint : midpoint ℝ π₁ π₂ = π := by
        calc
          midpoint ℝ π₁ π₂ = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂ := by
            rw [midpoint_eq_smul_add, smul_add]
            norm_num
          _ = π := hmid.symm
      simpa [hmidpoint] using midpoint_mem_openSegment (𝕜 := ℝ) π₁ π₂
    have hleft : π₁ = π := hπ.2 π₁ (mem_pure_integer_valid_functions_iff.mpr hπ₁)
        π₂ (mem_pure_integer_valid_functions_iff.mpr hπ₂) hseg
    have hright : π₂ = π := by
      have : π ∈ openSegment ℝ π π₂ := by simpa [hleft] using hseg
      exact (left_mem_openSegment_iff.mp this).symm
    exact ⟨hleft.symm, hright.symm⟩

/-- For a fixed finitely supported integer assignment, unit lower bounds on the weighted sums
of two coefficient functions imply the same bound for their midpoint. -/
theorem pure_integer_one_le_sum_of_eq_midpoint
    {π π₁ π₂ : (Fin q → ℝ) → ℝ}
    (hπ : π = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂)
    {x : (Fin q → ℝ) →₀ ℤ}
    (h₁ : 1 ≤ x.sum (fun r n ↦ (n : ℝ) * π₁ r))
    (h₂ : 1 ≤ x.sum (fun r n ↦ (n : ℝ) * π₂ r)) :
    1 ≤ x.sum (fun r n ↦ (n : ℝ) * π r) := by
  -- Rewrite the target cut sum as the midpoint of the two premise cut sums.
  rw [hπ, pure_integer_sum_combo]
  linarith

/-- If valid coefficient functions `π'` and `π` satisfy `π' ≤ π` pointwise, then the reflected
coefficient function `r ↦ 2 * π r - π' r` is valid at the same shift. -/
theorem pure_integer_reflected_valid_function_of_le
    {f : Fin q → ℝ} {π π' : (Fin q → ℝ) → ℝ}
    (hπ : pure_integer_valid_function f π)
    (hπ' : pure_integer_valid_function f π')
    (hle : ∀ r, π' r ≤ π r) :
    pure_integer_valid_function f (fun r ↦ (2 : ℝ) * π r - π' r) := by
  have hπ'nonneg : ∀ r, 0 ≤ π' r := hπ'.nonneg
  refine
    { nonneg := ?_
      one_le_sum := ?_ }
  · -- Pointwise reflection preserves nonnegativity because `π'` sits below `π`.
    intro r
    linarith [hπ.nonneg r, hπ'nonneg r, hle r]
  · -- For feasible assignments, the reflected cut sum is `2 * sum π - sum π'`, and the second
    -- sum is bounded above by the first one because all assignment coefficients are nonnegative.
    intro x hx
    rw [show x.sum (fun r n ↦ (n : ℝ) * ((fun r ↦ (2 : ℝ) * π r - π' r) r)) =
        x.sum (fun r n ↦ (n : ℝ) * ((2 : ℝ) • π + (-1 : ℝ) • π') r) by
          simp [Pi.smul_apply, sub_eq_add_neg, mul_comm]]
    rw [pure_integer_sum_combo]
    have hx' : pure_integer_feasible_point f x := hx
    have hπ_sum : 1 ≤ x.sum (fun r n ↦ (n : ℝ) * π r) :=
      pure_integer_valid_function_one_le_sum hπ hx
    have hπ'_sum : x.sum (fun r n ↦ (n : ℝ) * π' r) ≤ x.sum (fun r n ↦ (n : ℝ) * π r) :=
      pure_integer_sum_le_of_le hx'.nonneg hle
    linarith

/-- Every extreme valid coefficient function for the pure integer infinite relaxation is minimal. -/
theorem pure_integer_extreme_valid_function.isMinimal
    {f : Fin q → ℝ} {π : (Fin q → ℝ) → ℝ}
    (hπ : pure_integer_extreme_valid_function f π) :
    pure_integer_minimal_valid_function f π := by
  have hπvalid : pure_integer_valid_function f π :=
    { nonneg := hπ.nonneg
      one_le_sum := hπ.one_le_sum }
  refine
    { nonneg := hπ.nonneg
      one_le_sum := hπ.one_le_sum
      eq_of_le := ?_ }
  intro π' hπ' hle
  let ρ : (Fin q → ℝ) → ℝ := fun r ↦ (2 : ℝ) * π r - π' r
  have hρ : pure_integer_valid_function f ρ :=
    pure_integer_reflected_valid_function_of_le hπvalid hπ' hle
  have hmid : π = (1 / 2 : ℝ) • π' + (1 / 2 : ℝ) • ρ := by
    -- The dominated function and its reflection have midpoint `π`.
    ext r
    dsimp [ρ]
    ring
  -- Extremality forces the reflected partner and the dominated valid function to coincide with `π`.
  exact (hπ.eq_of_eq_midpoint hπ' hρ hmid).1.symm
