/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.CuttingStock
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Nat.Find

/-!
# Optimal assignments for cutting stock

The finitely supported pattern model agrees with the Gilmore–Gomory demand and objective
formulations on its active patterns. Single-item patterns give feasibility and a least
stock count exists. Trimming one item from a used pattern preserves the stock count,
so an optimum can be chosen to meet every demand exactly.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 8.4.
-/

public section

noncomputable section

open scoped BigOperators

namespace CuttingStock

variable {m : ℕ}

/-- The finite family of active cutting patterns used by `x`. -/
@[expose] def Assignment.activePatterns
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) : Finset (Fin m → ℕ) :=
  x.support.map ⟨Subtype.val, fun _ _ h ↦ Subtype.ext h⟩

/-- The finitely supported multiplicity profile on raw patterns, extending `x` by zero
outside the width-feasible patterns. -/
@[expose] def Assignment.patternCount
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) : (Fin m → ℕ) →₀ ℕ :=
  Finsupp.embDomain
    ⟨Subtype.val, fun _ _ h ↦ Subtype.ext h⟩
    x

/-- The multiplicity of each raw pattern in `x`, extended by zero off the width-feasible set,
viewed as an ordinary function. -/
abbrev Assignment.toPatternCount
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) : (Fin m → ℕ) → ℕ :=
  x.patternCount

/-- On a width-feasible pattern, the raw profile equals its multiplicity in the assignment. -/
@[simp] theorem Assignment.patternCount_apply_of_mem
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) (s : Fin m → ℕ) (hs : s ∈ patterns W w) :
    x.patternCount s = x ⟨s, hs⟩ := by
  unfold patternCount
  exact Finsupp.embDomain_apply_self
    ⟨Subtype.val, fun _ _ h ↦ Subtype.ext h⟩
    x
    ⟨s, hs⟩

/-- The raw multiplicity profile vanishes outside the width-feasible pattern set. -/
@[simp] theorem Assignment.patternCount_apply_of_not_mem
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) (s : Fin m → ℕ) (hs : s ∉ patterns W w) :
    x.patternCount s = 0 := by
  refine Finsupp.embDomain_of_notMem_range
    ⟨Subtype.val, fun _ _ h ↦ Subtype.ext h⟩
    x
    s
    ?_
  rintro ⟨t, rfl⟩
  exact hs t.2

/-- The support of the raw multiplicity profile is exactly the active pattern family. -/
@[simp] theorem Assignment.support_patternCount
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) :
    x.patternCount.support = x.activePatterns := rfl

/-- The active pattern family has exactly one element for each nonzero usage entry. -/
@[simp] theorem Assignment.card_activePatterns
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) :
    x.activePatterns.card = x.support.card := by
  exact Finset.card_map _

/-- Summing delivered copies over the subtype support agrees with the raw
active-pattern sum. -/
lemma Assignment.coordinateSum_eq_activePatterns_sum
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) (i : Fin m) :
    x.support.sum (fun s : patterns W w ↦ s.1 i * x s) =
      x.activePatterns.sum (fun s ↦ s i * x.patternCount s) := by
  rw [activePatterns, Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ ↦
    congrArg (fun n ↦ s.1 i * n) (patternCount_apply_of_mem x s.1 s.2).symm

/-- An assignment is feasible exactly when its active raw patterns and their multiplicities
satisfy the Gilmore–Gomory demand inequalities. -/
theorem Assignment.feasible_iff_activePatterns
    {w : Fin m → ℕ} {W : ℕ}
    (b : Fin m → ℕ) (x : Assignment W w) :
    feasible W w b x ↔ ∀ i, b i ≤ x.activePatterns.sum (fun s ↦ s i * x.patternCount s) := by
  rw [CuttingStock.feasible_iff]
  exact forall_congr' fun i ↦ by
    change (b i ≤ x.support.sum (fun s ↦ s.1 i * x s)) ↔ _
    rw [coordinateSum_eq_activePatterns_sum x i]

/-- An assignment covers demand `b` exactly when its raw multiplicities belong to the
Gilmore–Gomory feasible set on its active patterns. -/
theorem Assignment.feasible_eq_gilmoreGomory
    {w : Fin m → ℕ} {W : ℕ}
    (b : Fin m → ℕ) (x : Assignment W w) :
    feasible W w b x = (x.toPatternCount ∈ gilmore_gomory_feasible_set b x.activePatterns) :=
  propext ((Assignment.feasible_iff_activePatterns b x).trans
    (mem_gilmore_gomory_feasible_set_iff b x.activePatterns x.toPatternCount).symm)

/-- The cutting-stock objective is the Gilmore–Gomory roll count obtained by summing
the multiplicities of the active raw patterns. -/
theorem Assignment.objective_eq_activePatterns_sum
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) :
    objective x = x.activePatterns.sum x.patternCount := by
  rw [objective_eq_sum, Finsupp.sum, activePatterns, Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ ↦ (patternCount_apply_of_mem x s.1 s.2).symm

/-- The roll count of an assignment equals the Gilmore–Gomory objective of its raw
multiplicities on its active patterns. -/
theorem Assignment.objective_eq_gilmoreGomory
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) :
    objective x = gilmore_gomory_objective x.activePatterns x.toPatternCount :=
  (Assignment.objective_eq_activePatterns_sum x).trans
    (gilmore_gomory_objective_eq x.activePatterns x.toPatternCount).symm

/-- A cutting-stock solution is optimal when it is feasible and minimizes the number of used
stock rolls among all feasible solutions. -/
@[expose] def IsOptimal
    {w : Fin m → ℕ} {W : ℕ}
    (b : Fin m → ℕ) (x : Assignment W w) : Prop :=
  feasible W w b x ∧
    ∀ y : Assignment W w,
      feasible W w b y → objective x ≤ objective y

/-- Unfolding characterization of optimality for the cutting-stock problem. -/
theorem isOptimal_iff
    {w : Fin m → ℕ} {W : ℕ}
    (b : Fin m → ℕ) (x : Assignment W w) :
    IsOptimal b x ↔
      feasible W w b x ∧
        ∀ y : Assignment W w, feasible W w b y → objective x ≤ objective y :=
  Iff.rfl

/-- Exact demand means that the raw pattern-count profile hits the
requested demand vector coordinatewise with equality. -/
@[expose] def ExactDemand
    {w : Fin m → ℕ} {W : ℕ}
    (b : Fin m → ℕ) (x : Assignment W w) : Prop :=
  ∀ i, x.patternCount.sum (fun s n ↦ s i * n) = b i

/-- Active raw patterns are exactly those with positive multiplicity in
`patternCount`. -/
lemma Assignment.mem_activePatterns_iff
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) (s : Fin m → ℕ) :
    s ∈ x.activePatterns ↔ 0 < x.patternCount s := by
  -- Rewrite support membership through the raw pattern-count profile.
  rw [← Assignment.support_patternCount, Finsupp.mem_support_iff]
  exact Nat.pos_iff_ne_zero.symm

/-- Summing over `patternCount` is the same as summing over the active
raw pattern family `activePatterns`. -/
lemma Assignment.patternCount_sum_eq_activePatterns_sum
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) (i : Fin m) :
    x.patternCount.sum (fun s n ↦ s i * n) =
      x.activePatterns.sum (fun s ↦ s i * x.patternCount s) := by
  -- The two sums have the same support and the same summand on each active pattern.
  rw [Finsupp.sum, Assignment.support_patternCount]

/-- Exact demand can be read as a support-indexed weighted sum identity.
-/
lemma ExactDemand.coordinateSum_eq
    {w : Fin m → ℕ} {W : ℕ}
    {b : Fin m → ℕ} {x : Assignment W w}
    (hx : ExactDemand b x) (i : Fin m) :
    x.support.sum (fun s : patterns W w ↦ s.1 i * x s) = b i := by
  -- Transport the exact-demand identity from `patternCount` to the subtype support.
  calc
    x.support.sum (fun s : patterns W w ↦ s.1 i * x s) =
        x.activePatterns.sum (fun s ↦ s i * x.patternCount s) :=
      Assignment.coordinateSum_eq_activePatterns_sum x i
    _ = x.patternCount.sum (fun s n ↦ s i * n) := (Assignment.patternCount_sum_eq_activePatterns_sum x i).symm
    _ = b i := hx i

/-- An exact-demand usage is automatically feasible for the covering
formulation. -/
lemma ExactDemand.feasible
    {w : Fin m → ℕ} {W : ℕ}
    {b : Fin m → ℕ} {x : Assignment W w}
    (hx : ExactDemand b x) :
    feasible W w b x := by
  rw [CuttingStock.feasible_iff]
  intro i
  exact le_of_eq (hx.coordinateSum_eq i).symm

/-- Lowering one coordinate of a raw pattern by one copy. -/
@[expose] def decrementPattern
    (s : Fin m → ℕ) (i : Fin m) : Fin m → ℕ :=
  s - Pi.single i 1

/-- Decrementing one positive coordinate keeps a cutting pattern feasible.
-/
lemma decrementPattern_mem
    {w : Fin m → ℕ} {W : ℕ}
    {s : Fin m → ℕ} {i : Fin m}
    (hs : s ∈ patterns W w)
    (_hsi : 0 < s i) :
    decrementPattern s i ∈ patterns W w := by
  exact mem_patterns_of_le (fun j ↦ Nat.sub_le (s j) _) hs

/-- Away from the decremented coordinate, the raw pattern is unchanged.
-/
lemma decrementPattern_apply_ne
    {s : Fin m → ℕ} {i j : Fin m}
    (hji : j ≠ i) :
    decrementPattern s i j = s j := by
  -- Off the active coordinate, subtracting `Pi.single i 1` does nothing.
  simp [decrementPattern, hji]

/-- At the decremented coordinate, one copy is removed. -/
lemma decrementPattern_apply_self
    {s : Fin m → ℕ} {i : Fin m}
    (_hsi : 0 < s i) :
    decrementPattern s i i = s i - 1 := by
  -- At the active coordinate, `Pi.single i 1` subtracts exactly one unit.
  simp [decrementPattern]

/-- The total item count of a decremented pattern drops by one. -/
private lemma sum_decrementPattern_add_one
    {s : Fin m → ℕ} {i : Fin m}
    (hsi : 0 < s i) :
    (∑ j, decrementPattern s i j) + 1 = ∑ j, s j := by
  -- Isolate the modified coordinate and use the off-coordinate normalization lemmas.
  have hErase :
      (Finset.univ.erase i).sum (fun j : Fin m ↦ decrementPattern s i j) =
        (Finset.univ.erase i).sum (fun j : Fin m ↦ s j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hji : j ≠ i := by
      simpa [Finset.mem_erase] using hj
    exact decrementPattern_apply_ne hji
  calc
    (∑ j, decrementPattern s i j) + 1 =
        ((Finset.univ.erase i).sum (fun j : Fin m ↦ decrementPattern s i j) +
          decrementPattern s i i) + 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    _ = ((Finset.univ.erase i).sum (fun j : Fin m ↦ s j) + (s i - 1)) + 1 := by
      rw [hErase, decrementPattern_apply_self hsi]
    _ = (Finset.univ.erase i).sum (fun j : Fin m ↦ s j) + s i := by
      have hs_step : s i - 1 + 1 = s i := by
        simpa [Nat.pred_eq_sub_one, Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hsi
      rw [Nat.add_assoc, hs_step]
    _ = ∑ j, s j := by
      symm
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]

/-- The singleton pattern `Pi.single i 1` fits in one stock roll. -/
lemma singleItemPattern_mem
    (w : Fin m → ℕ) (W : ℕ)
    (hw_le : ∀ i, w i ≤ W)
    (i : Fin m) :
    Pi.single i (1 : ℕ) ∈ patterns W w := by
  -- The weighted width of a singleton pattern is exactly the width of its unique active item.
  rw [mem_patterns_iff]
  simpa [Pi.single_apply] using hw_le i

/-- The canonical exact feasible witness uses one singleton pattern for
each item class, repeated `b i` times. -/
@[expose] def singleItemAssignment
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℕ)
    (hw_le : ∀ i, w i ≤ W) :
    Assignment W w :=
  ∑ i, Finsupp.single ⟨Pi.single i (1 : ℕ), singleItemPattern_mem w W hw_le i⟩ (b i)

/-- The raw profile of `singleItemAssignment` counts `b i` copies of the singleton pattern
for each item class `i`. -/
lemma patternCount_singleItemAssignment
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℕ)
    (hw_le : ∀ i, w i ≤ W) :
    (singleItemAssignment w W b hw_le).patternCount =
      ∑ i, Finsupp.single (Pi.single i (1 : ℕ)) (b i) := by
  classical
  -- Push the subtype-to-raw embedding through the finite sum of singleton usage entries.
  rw [singleItemAssignment, Assignment.patternCount, Finsupp.embDomain_eq_mapDomain]
  rw [Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finsupp.mapDomain_single]
  rfl

/-- The explicit singleton raw-pattern family delivers exactly `b j` in
coordinate `j`. -/
lemma singletonPatternFamily_exactCoordinate
    (b : Fin m → ℕ) (j : Fin m) :
    (∑ i, Finsupp.single (Pi.single i (1 : ℕ)) (b i)).sum
        (fun s n ↦ s j * n) = b j := by
  let delivered : ((Fin m → ℕ) →₀ ℕ) →+ ℕ :=
    { toFun := fun x ↦ x.sum (fun s n ↦ s j * n)
      map_zero' := by
        simp
      map_add' := by
        intro x y
        -- Distribute the coordinate-delivery functional across addition of raw pattern counts.
        rw [Finsupp.sum_add_index']
        · intro s
          simp
        · intro s
          exact Nat.left_distrib (s j) }
  -- Evaluate the additive coordinate-delivery functional on the finite singleton sum.
  change delivered (∑ i, Finsupp.single (Pi.single i (1 : ℕ)) (b i)) = b j
  rw [map_sum]
  have delivered_single (i : Fin m) :
      delivered (Finsupp.single (Pi.single i (1 : ℕ)) (b i)) =
        (Pi.single i (1 : ℕ) : Fin m → ℕ) j * b i := by
    change (Finsupp.single (Pi.single i (1 : ℕ)) (b i)).sum
      (fun (s : Fin m → ℕ) n ↦ s j * n) = _
    exact Finsupp.sum_single_index (h := fun (s : Fin m → ℕ) n ↦ s j * n)
      (Nat.mul_zero _)
  simp_rw [delivered_single]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [Pi.single_apply]
  · intro i _ hij
    simp [Pi.single_apply, Ne.symm hij]

/-- `singleItemAssignment` realizes the demand vector exactly. -/
lemma singleItemAssignment_exactDemand
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℕ)
    (hw_le : ∀ i, w i ≤ W) :
    ExactDemand b (singleItemAssignment w W b hw_le) := by
  intro j
  -- Rewrite the raw pattern-count profile to the explicit sum of singleton patterns.
  rw [patternCount_singleItemAssignment]
  -- Evaluate the resulting singleton family through the reusable coordinate-delivery helper.
  exact singletonPatternFamily_exactCoordinate b j

/-- The singleton-pattern witness is feasible for the cutting-stock
problem. -/
lemma singleItemAssignment_feasible
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℕ)
    (hw_le : ∀ i, w i ≤ W) :
    feasible W w b (singleItemAssignment w W b hw_le) :=
  (singleItemAssignment_exactDemand w W b hw_le).feasible

/-- Minimizing the natural-valued objective over the nonempty feasible set
produces an optimal cutting-stock usage. -/
lemma exists_optimal_assignment
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℕ)
    (hw_le : ∀ i, w i ≤ W) :
    ∃ x : Assignment W w, IsOptimal b x := by
  classical
  let P : ℕ → Prop := fun t ↦ ∃ x : Assignment W w, feasible W w b x ∧ objective x = t
  have hP : ∃ t, P t := by
    -- The singleton-pattern witness certifies nonemptiness of the feasible set.
    refine ⟨objective (singleItemAssignment w W b hw_le), singleItemAssignment w W b hw_le, ?_, rfl⟩
    exact singleItemAssignment_feasible w W b hw_le
  rcases Nat.find_spec hP with ⟨x, hx_feasible, hx_objective⟩
  refine ⟨x, ?_⟩
  constructor
  · exact hx_feasible
  · intro y hy
    -- Any competing feasible solution contributes another admissible objective value.
    have hmin : Nat.find hP ≤ objective y := by
      exact Nat.find_min' hP ⟨y, hy, rfl⟩
    rw [hx_objective]
    exact hmin

/-- The total delivered mass counts all items cut across all rolls. -/
private def deliveryMass
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) : ℕ :=
  x.sum (fun s n ↦ (∑ i, s.1 i) * n)

/-- A positive delivered coordinate must come from some active pattern
with a positive entry in that coordinate. -/
private lemma exists_mem_support_with_pos_of_coordinate_sum_pos
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w) (i : Fin m)
    (hpos : 0 < x.support.sum (fun s : patterns W w ↦ s.1 i * x s)) :
    ∃ s ∈ x.support, 0 < s.1 i := by
  classical
  by_contra hnone
  have hsum_zero :
      x.support.sum (fun s : patterns W w ↦ s.1 i * x s) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro s hs
    have hs_zero : s.1 i = 0 := by
      by_contra hs_pos
      exact hnone ⟨s, hs, Nat.pos_of_ne_zero hs_pos⟩
    simp [hs_zero]
  simp [hsum_zero] at hpos

/-- The decremented raw pattern, viewed again as a cutting pattern. -/
abbrev trimmedPattern
    {w : Fin m → ℕ} {W : ℕ}
    (s : patterns W w) (i : Fin m) (hsi : 0 < s.1 i) :
    patterns W w :=
  ⟨decrementPattern s.1 i, decrementPattern_mem s.2 hsi⟩

/-- Decrementing a positive coordinate really changes the active pattern.
-/
private lemma trimmedPattern_ne
    {w : Fin m → ℕ} {W : ℕ}
    {s : patterns W w} {i : Fin m}
    (hsi : 0 < s.1 i) :
    trimmedPattern s i hsi ≠ s := by
  -- Compare the decremented coordinate to the original positive coordinate.
  intro hEq
  have hcoord :
      decrementPattern s.1 i i = s.1 i := by
    exact congrArg (fun t : patterns W w ↦ t.1 i) hEq
  rw [decrementPattern_apply_self hsi] at hcoord
  have hlt : s.1 i - 1 < s.1 i := by
    simpa [Nat.pred_eq_sub_one] using Nat.pred_lt (Nat.ne_of_gt hsi)
  exact (Nat.ne_of_lt hlt) hcoord

/-- Decrease the multiplicity of `s` by one using natural subtraction, then add one roll
of the pattern obtained by removing an item in coordinate `i`. -/
@[expose] def Assignment.trim
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w)
    (s : patterns W w) (i : Fin m) (hsi : 0 < s.1 i) :
    Assignment W w :=
  let sDec := trimmedPattern s i hsi
  (x.update s (x s - 1)).update sDec (x sDec + 1)

/-- Every additive statistic on multiplicities changes by exchanging one
copy of `s` for one copy of its decremented pattern. -/
lemma Assignment.trim_sum_exchange
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w)
    {s : patterns W w} {i : Fin m}
    (hs : s ∈ x.support) (hsi : 0 < s.1 i)
    (g : patterns W w → ℕ → ℕ)
    (hg0 : ∀ t, g t 0 = 0)
    (hadd : ∀ t a₁ a₂, g t (a₁ + a₂) = g t a₁ + g t a₂) :
    (Assignment.trim x s i hsi).sum g + g s 1 =
      x.sum g + g (trimmedPattern s i hsi) 1 := by
  classical
  let sDec : patterns W w := trimmedPattern s i hsi
  have hs_pos : 0 < x s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
  have hsDec_ne : sDec ≠ s := trimmedPattern_ne hsi
  have hs_cancel : g s (x s - 1) + g s 1 = g s (x s) := by
    -- Regroup the removed copy as `x s = (x s - 1) + 1`.
    calc
      g s (x s - 1) + g s 1 = g s ((x s - 1) + 1) := by
        symm
        exact hadd s (x s - 1) 1
      _ = g s (x s) := by
        have hs_step : x s - 1 + 1 = x s := by
          simpa [Nat.pred_eq_sub_one, Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hs_pos
        rw [hs_step]
  have hsDec_split : g sDec (x sDec + 1) = g sDec (x sDec) + g sDec 1 := by
    -- The new decremented pattern contributes one extra copy.
    simpa [sDec] using hadd sDec (x sDec) 1
  have hfirst :
      (Assignment.trim x s i hsi).sum g + g sDec (x sDec) =
        (x.update s (x s - 1)).sum g + (g sDec (x sDec) + g sDec 1) := by
    -- Expand the second update and use that it acts away from `s`.
    simpa [Assignment.trim, sDec, hsDec_ne, hsDec_split, add_assoc] using
      (Finsupp.sum_update_add (x.update s (x s - 1)) sDec (x sDec + 1) g hg0 hadd)
  have hsecond :
      (x.update s (x s - 1)).sum g + g s 1 = x.sum g := by
    -- Expand the first update and use that `s` had positive multiplicity.
    have hupdate :
        (x.update s (x s - 1)).sum g + g s (x s) =
          x.sum g + g s (x s - 1) := by
      simpa using
        (Finsupp.sum_update_add x s (x s - 1) g hg0 hadd)
    have hupdate' :
        ((x.update s (x s - 1)).sum g + g s 1) + g s (x s - 1) =
          x.sum g + g s (x s - 1) := by
      rw [← hs_cancel] at hupdate
      omega
    exact Nat.add_right_cancel hupdate'
  have htrim :
      (Assignment.trim x s i hsi).sum g =
        (x.update s (x s - 1)).sum g + g sDec 1 := by
    have hfirst' :
        (Assignment.trim x s i hsi).sum g + g sDec (x sDec) =
          ((x.update s (x s - 1)).sum g + g sDec 1) + g sDec (x sDec) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hfirst
    exact Nat.add_right_cancel hfirst'
  calc
    (Assignment.trim x s i hsi).sum g + g s 1 =
        ((x.update s (x s - 1)).sum g + g sDec 1) + g s 1 := by
      rw [htrim]
    _ = x.sum g + g sDec 1 := by
      have hsecond' :
          ((x.update s (x s - 1)).sum g + g s 1) + g sDec 1 =
            x.sum g + g sDec 1 := by
        exact congrArg (fun n ↦ n + g sDec 1) hsecond
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsecond'

/-- Trimming one oversupplied coordinate lowers exactly that coordinate's
delivered sum by one and leaves all other coordinates unchanged. -/
lemma Assignment.trim_coordinateSum
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w)
    {s : patterns W w} {i : Fin m}
    (hs : s ∈ x.support) (hsi : 0 < s.1 i)
    (j : Fin m) :
    (Assignment.trim x s i hsi).sum (fun t n ↦ t.1 j * n) + (if j = i then 1 else 0) =
      x.sum (fun t n ↦ t.1 j * n) := by
  classical
  let sDec : patterns W w := trimmedPattern s i hsi
  have hExchange :
      (Assignment.trim x s i hsi).sum (fun t n ↦ t.1 j * n) + s.1 j =
        x.sum (fun t n ↦ t.1 j * n) + sDec.1 j := by
    -- Use the generic one-copy exchange on the coordinate-delivery statistic.
    simpa [sDec] using
      Assignment.trim_sum_exchange x hs hsi
        (g := fun t n ↦ t.1 j * n)
        (hg0 := by intro t; simp)
        (hadd := by
          intro t a₁ a₂
          exact Nat.left_distrib _ _ _)
  by_cases hji : j = i
  · have hsDec_coord : sDec.1 j + 1 = s.1 j := by
      -- At the trimmed coordinate the decremented pattern loses exactly one copy.
      rw [hji]
      change decrementPattern s.1 i i + 1 = s.1 i
      rw [decrementPattern_apply_self hsi]
      exact Nat.succ_pred_eq_of_pos hsi
    have htrim_j :
        (Assignment.trim x s i hsi).sum (fun t n ↦ t.1 j * n) + 1 =
          x.sum (fun t n ↦ t.1 j * n) := by
      have hExchange' :
          ((Assignment.trim x s i hsi).sum (fun t n ↦ t.1 j * n) + 1) + sDec.1 j =
            x.sum (fun t n ↦ t.1 j * n) + sDec.1 j := by
        omega
      exact Nat.add_right_cancel hExchange'
    simpa [hji] using htrim_j
  · have hsDec_coord : sDec.1 j = s.1 j := by
      -- Away from the trimmed coordinate the raw pattern is unchanged.
      change decrementPattern s.1 i j = s.1 j
      exact decrementPattern_apply_ne hji
    have htrim_j :
        (Assignment.trim x s i hsi).sum (fun t n ↦ t.1 j * n) =
          x.sum (fun t n ↦ t.1 j * n) := by
      have hExchange' :
          (Assignment.trim x s i hsi).sum (fun t n ↦ t.1 j * n) + s.1 j =
            x.sum (fun t n ↦ t.1 j * n) + s.1 j := by
        simpa [hsDec_coord] using hExchange
      exact Nat.add_right_cancel hExchange'
    simpa [hji] using htrim_j

/-- Trimming one oversupplied coordinate lowers the total delivered item
mass by exactly one. -/
private lemma trim_deliveryMass
    {w : Fin m → ℕ} {W : ℕ}
    (x : Assignment W w)
    {s : patterns W w} {i : Fin m}
    (hs : s ∈ x.support) (hsi : 0 < s.1 i) :
    deliveryMass (Assignment.trim x s i hsi) + 1 = deliveryMass x := by
  classical
  let sDec : patterns W w := trimmedPattern s i hsi
  have hExchange :
      deliveryMass (Assignment.trim x s i hsi) + (∑ j, s.1 j) =
        deliveryMass x + (∑ j, sDec.1 j) := by
    -- Apply the generic exchange to the total delivered-item statistic.
    simpa [deliveryMass, sDec] using
      Assignment.trim_sum_exchange x hs hsi
        (g := fun t n ↦ (∑ j, t.1 j) * n)
        (hg0 := by intro t; simp)
        (hadd := by
          intro t a₁ a₂
          exact Nat.left_distrib _ _ _)
  have hsDec_sum : (∑ j, sDec.1 j) + 1 = ∑ j, s.1 j := by
    -- The decremented pattern loses exactly one total item.
    simpa [sDec] using sum_decrementPattern_add_one (s := s.1) (i := i) hsi
  have hExchange' :
      (deliveryMass (Assignment.trim x s i hsi) + 1) + ∑ j, sDec.1 j =
        deliveryMass x + ∑ j, sDec.1 j := by
    omega
  exact Nat.add_right_cancel hExchange'

/-- Minimizing total delivered mass among optimal usages yields an exact
optimal usage. -/
lemma exists_exact_optimal_assignment
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℕ)
    (hw_le : ∀ i, w i ≤ W) :
    ∃ x : Assignment W w, IsOptimal b x ∧ ExactDemand b x := by
  classical
  let P : ℕ → Prop := fun t ↦ ∃ x : Assignment W w, IsOptimal b x ∧ deliveryMass x = t
  have hP : ∃ t, P t := by
    -- The set of optimal usages is nonempty because the feasible set is nonempty.
    obtain ⟨x, hxOptimal⟩ := exists_optimal_assignment w W b hw_le
    exact ⟨deliveryMass x, x, hxOptimal, rfl⟩
  rcases Nat.find_spec hP with ⟨x, hxOptimal, hxMass⟩
  refine ⟨x, hxOptimal, ?_⟩
  by_contra hxNotExact
  have hxSupportNotExact : ¬ ∀ i, x.sum (fun s n ↦ s.1 i * n) = b i := by
    -- Rewrite exact demand through the subtype-indexed weighted support sums.
    intro hSupportExact
    apply hxNotExact
    intro i
    calc
      x.patternCount.sum (fun s n ↦ s i * n) =
          x.activePatterns.sum (fun s ↦ s i * x.patternCount s) :=
        Assignment.patternCount_sum_eq_activePatterns_sum x i
      _ = x.sum (fun s n ↦ s.1 i * n) :=
        (Assignment.coordinateSum_eq_activePatterns_sum x i).symm
      _ = b i := hSupportExact i
  obtain ⟨i, hiNotExact⟩ := not_forall.mp hxSupportNotExact
  have hfeasible_i :
      b i ≤ x.sum (fun s n ↦ s.1 i * n) := by
    -- Feasibility gives the lower bound on each delivered coordinate.
    calc
      b i ≤ x.activePatterns.sum (fun s ↦ s i * x.patternCount s) :=
        (Assignment.feasible_iff_activePatterns b x).mp hxOptimal.1 i
      _ = x.sum (fun s n ↦ s.1 i * n) :=
        (Assignment.coordinateSum_eq_activePatterns_sum x i).symm
  have hoversupply :
      b i < x.sum (fun s n ↦ s.1 i * n) := by
    exact Nat.lt_of_le_of_ne hfeasible_i (by
      intro hEq
      exact hiNotExact hEq.symm)
  have hcoordinate_pos :
      0 < x.sum (fun s n ↦ s.1 i * n) := by
    exact lt_of_lt_of_le (Nat.succ_pos _) (Nat.succ_le_of_lt hoversupply)
  obtain ⟨s, hs, hsi⟩ := exists_mem_support_with_pos_of_coordinate_sum_pos x i hcoordinate_pos
  let y : Assignment W w := Assignment.trim x s i hsi
  have hyFeasible : feasible W w b y := by
    -- The trimmed usage only reduces the oversupplied coordinate by one.
    rw [Assignment.feasible_iff_activePatterns]
    intro j
    have hxj :
        b j ≤ x.sum (fun t n ↦ t.1 j * n) := by
      calc
        b j ≤ x.activePatterns.sum (fun s ↦ s j * x.patternCount s) :=
          (Assignment.feasible_iff_activePatterns b x).mp hxOptimal.1 j
        _ = x.sum (fun t n ↦ t.1 j * n) :=
          (Assignment.coordinateSum_eq_activePatterns_sum x j).symm
    have htrim_j :
        y.sum (fun t n ↦ t.1 j * n) + (if j = i then 1 else 0) =
          x.sum (fun t n ↦ t.1 j * n) :=
      Assignment.trim_coordinateSum x hs hsi j
    by_cases hji : j = i
    · have htrim_eq :
          y.sum (fun t n ↦ t.1 j * n) + 1 =
            x.sum (fun t n ↦ t.1 j * n) := by
        simpa [hji] using htrim_j
      have hxj' : b j + 1 ≤ x.sum (fun t n ↦ t.1 j * n) := by
        rw [hji]
        exact Nat.succ_le_of_lt hoversupply
      have hyj' : b j ≤ y.sum (fun t n ↦ t.1 j * n) := by
        have hstep : b j + 1 ≤ y.sum (fun t n ↦ t.1 j * n) + 1 := by
          simpa [htrim_eq] using hxj'
        exact Nat.succ_le_succ_iff.mp hstep
      calc
        b j ≤ y.sum (fun t n ↦ t.1 j * n) := hyj'
        _ = y.activePatterns.sum (fun s ↦ s j * y.patternCount s) :=
          Assignment.coordinateSum_eq_activePatterns_sum y j
    · have htrim_eq :
          y.sum (fun t n ↦ t.1 j * n) =
            x.sum (fun t n ↦ t.1 j * n) := by
        simpa [hji] using htrim_j
      have hyj' : b j ≤ y.sum (fun t n ↦ t.1 j * n) := by
        simpa [htrim_eq] using hxj
      calc
        b j ≤ y.sum (fun t n ↦ t.1 j * n) := hyj'
        _ = y.activePatterns.sum (fun s ↦ s j * y.patternCount s) :=
          Assignment.coordinateSum_eq_activePatterns_sum y j
  have hyObjective : objective y = objective x := by
    -- The trim exchanges one active roll for another, so the objective is unchanged.
    have hsum_eq :
        y.sum (fun _ n ↦ n) = x.sum (fun _ n ↦ n) := by
      have hExchange :
          y.sum (fun _ n ↦ n) + 1 = x.sum (fun _ n ↦ n) + 1 := by
        simpa [y] using
          Assignment.trim_sum_exchange x hs hsi
            (g := fun _ n ↦ n)
            (hg0 := by intro t; rfl)
            (hadd := by intro t a₁ a₂; rfl)
      exact Nat.add_right_cancel hExchange
    calc
      objective y = y.sum (fun _ n ↦ n) := objective_eq_sum y
      _ = x.sum (fun _ n ↦ n) := hsum_eq
      _ = objective x := (objective_eq_sum x).symm
  have hyOptimal : IsOptimal b y := by
    constructor
    · exact hyFeasible
    · intro z hz
      rw [hyObjective]
      exact hxOptimal.2 z hz
  have hyMass_lt : deliveryMass y < deliveryMass x := by
    -- The trim removes exactly one delivered item from the oversupplied coordinate.
    have hmass : deliveryMass y + 1 = deliveryMass x := by
      simpa [y] using trim_deliveryMass x hs hsi
    simpa [hmass] using Nat.lt_succ_self (deliveryMass y)
  have hmin : Nat.find hP ≤ deliveryMass y := by
    exact Nat.find_min' hP ⟨y, hyOptimal, rfl⟩
  have hx_le_y : deliveryMass x ≤ deliveryMass y := by
    simpa [hxMass] using hmin
  exact (Nat.not_lt_of_ge hx_le_y) hyMass_lt

end CuttingStock
