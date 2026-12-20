/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.CuttingStock
public import ReasLib.Optimization.CuttingStock.ColumnGeneration
import all ReasLib.Optimization.CuttingStock
import all ReasLib.Optimization.CuttingStock.ColumnGeneration

/-!
# Linear programming relaxation for cutting stock

The restricted master problem uses nonnegative real coefficients on an active
set of cutting patterns to meet the item demands at minimum total cost. Its
assignments extend to the full master by summing the coefficients of indices
that represent the same pattern, preserving coverage and cost.

If the maximum pricing value is at most one, a nonnegative price vector is
feasible for the full dual. Equality of the restricted primal cost and the
dual objective then certifies optimality in the full master. A pattern with
pricing value above one has negative reduced cost.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 8.2.2.
-/

@[expose] public section

open scoped BigOperators

namespace CuttingStockColumnGeneration

universe u

variable {α : Type u} {m : ℕ}

/-- The restricted master problem attached to the active index set `S'` is feasible at `x` when
the covering inequalities hold, every variable is nonnegative, and the variables outside `S'`
vanish. -/
def indexed_master_feasible
    (S' : Finset α) (pattern : α → Fin m → ℕ) (b : Fin m → ℝ) (x : α → ℝ) : Prop :=
  (∀ i, b i ≤ Finset.sum S' (fun a ↦ (pattern a i : ℝ) * x a)) ∧
    (∀ a, 0 ≤ x a) ∧
      ∀ a ∉ S', x a = 0

/-- Unfolding characterization of restricted master feasibility. -/
theorem indexed_master_feasible_iff
    {S' : Finset α} {pattern : α → Fin m → ℕ} {b : Fin m → ℝ} {x : α → ℝ} :
    indexed_master_feasible S' pattern b x ↔
      (∀ i, b i ≤ Finset.sum S' (fun a ↦ (pattern a i : ℝ) * x a)) ∧
        (∀ a, 0 ≤ x a) ∧
          ∀ a ∉ S', x a = 0 :=
  Iff.rfl

/-- The feasible set of the restricted master problem on `S'`. -/
def indexed_master_feasible_set
    (S' : Finset α) (pattern : α → Fin m → ℕ) (b : Fin m → ℝ) : Set (α → ℝ) :=
  {x | indexed_master_feasible S' pattern b x}

/-- Membership in `indexed_master_feasible_set S' pattern b` is exactly restricted master
feasibility. -/
theorem mem_indexed_master_feasible_set_iff
    {S' : Finset α} {pattern : α → Fin m → ℕ} {b : Fin m → ℝ} {x : α → ℝ} :
    x ∈ indexed_master_feasible_set S' pattern b ↔
      indexed_master_feasible S' pattern b x :=
  Iff.rfl

/-- The dual of the restricted master problem is feasible at `π` when every pattern in `S'`
satisfies its reduced-cost inequality and `π` is coordinatewise nonnegative. -/
def indexed_master_dual_feasible
    (S' : Finset α) (pattern : α → Fin m → ℕ) (π : Fin m → ℝ) : Prop :=
  (∀ a ∈ S', ∑ i, (pattern a i : ℝ) * π i ≤ 1) ∧
    ∀ i, 0 ≤ π i

/-- Unfolding characterization of restricted master dual feasibility. -/
theorem indexed_master_dual_feasible_iff
    {S' : Finset α} {pattern : α → Fin m → ℕ} {π : Fin m → ℝ} :
    indexed_master_dual_feasible S' pattern π ↔
      (∀ a ∈ S', ∑ i, (pattern a i : ℝ) * π i ≤ 1) ∧
        ∀ i, 0 ≤ π i :=
  Iff.rfl

/-- The dual-feasible set of the restricted master problem on `S'`. -/
def indexed_master_dual_feasible_set
    (S' : Finset α) (pattern : α → Fin m → ℕ) : Set (Fin m → ℝ) :=
  {π | indexed_master_dual_feasible S' pattern π}

/-- Membership in `indexed_master_dual_feasible_set S' pattern` is exactly restricted dual
feasibility. -/
theorem mem_indexed_master_dual_feasible_set_iff
    {S' : Finset α} {pattern : α → Fin m → ℕ} {π : Fin m → ℝ} :
    π ∈ indexed_master_dual_feasible_set S' pattern ↔
      indexed_master_dual_feasible S' pattern π :=
  Iff.rfl

/-- The restricted master objective is the total mass assigned to the active pattern set `S'`. -/
def indexed_master_objective
    (S' : Finset α) (x : α → ℝ) : ℝ :=
  Finset.sum S' x

/-- A full cutting-stock master solution assigns finitely supported real weights to the
width-bounded pattern set `CuttingStock.patterns W w`. -/
abbrev PatternAssignment (w : Fin m → ℕ) (W : ℕ) :=
  CuttingStock.patterns W w →₀ ℝ

/-- An assignment on the width-bounded pattern set is feasible for the full master problem
when it covers each coordinate of demand `b` and all its weights are nonnegative. -/
def full_master_feasible
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℝ)
    (x : PatternAssignment w W) : Prop :=
  (∀ i, b i ≤ x.sum (fun z r ↦ (z.1 i : ℝ) * r)) ∧
    ∀ z, 0 ≤ x z

/-- Unfolding characterization of full cutting-stock master feasibility. -/
theorem full_master_feasible_iff
    {w : Fin m → ℕ} {W : ℕ} {b : Fin m → ℝ} {x : PatternAssignment w W} :
    full_master_feasible w W b x ↔
      (∀ i, b i ≤ x.sum (fun z r ↦ (z.1 i : ℝ) * r)) ∧
        ∀ z, 0 ≤ x z :=
  Iff.rfl

/-- The feasible set of the full cutting-stock master problem on `CuttingStock.patterns W w`. -/
def full_master_feasible_set
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℝ) :
    Set (PatternAssignment w W) :=
  {x | full_master_feasible w W b x}

/-- Membership in `full_master_feasible_set w W b` is exactly full master
feasibility. -/
theorem mem_full_master_feasible_set_iff
    {w : Fin m → ℕ} {W : ℕ} {b : Fin m → ℝ} {x : PatternAssignment w W} :
    x ∈ full_master_feasible_set w W b ↔
      full_master_feasible w W b x :=
  Iff.rfl

/-- The full master objective counts the total mass assigned to the width-bounded pattern set. -/
def full_master_objective
    {w : Fin m → ℕ} {W : ℕ} (x : PatternAssignment w W) : ℝ :=
  x.sum (fun _ r ↦ r)

/-- The objective values attained by feasible full-master solutions on `CuttingStock.patterns W w`. -/
def full_master_objective_values
    (w : Fin m → ℕ) (W : ℕ) (b : Fin m → ℝ) : Set ℝ :=
  full_master_objective '' full_master_feasible_set w W b

/-- The dual of the full cutting-stock master problem is feasible at `π` when every canonical
cutting pattern satisfies its reduced-cost inequality and `π` is coordinatewise nonnegative. -/
def full_master_dual_feasible
    (w : Fin m → ℕ) (W : ℕ) (π : Fin m → ℝ) : Prop :=
  (∀ z ∈ CuttingStock.patterns W w, pricing_objective π z ≤ 1) ∧
    ∀ i, 0 ≤ π i

/-- Unfolding characterization of full dual feasibility on `CuttingStock.patterns W w`. -/
theorem full_master_dual_feasible_iff
    {w : Fin m → ℕ} {W : ℕ} {π : Fin m → ℝ} :
    full_master_dual_feasible w W π ↔
      (∀ z ∈ CuttingStock.patterns W w, pricing_objective π z ≤ 1) ∧
        ∀ i, 0 ≤ π i :=
  Iff.rfl

/-- The objective values attained by feasible restricted master solutions on `S'`. -/
def indexed_master_objective_values
    (S' : Finset α) (pattern : α → Fin m → ℕ) (b : Fin m → ℝ) : Set ℝ :=
  indexed_master_objective S' '' indexed_master_feasible_set S' pattern b

/-- The objective values attained by dual-feasible restricted master solutions on `S'`. -/
def indexed_master_dual_objective_values
    (S' : Finset α) (pattern : α → Fin m → ℕ) (b : Fin m → ℝ) : Set ℝ :=
  master_dual_objective b '' indexed_master_dual_feasible_set S' pattern

/-- The pricing objective values attained on the width-bounded pattern set
`CuttingStock.patterns W w`. -/
def full_pricing_objective_values
    (w : Fin m → ℕ) (W : ℕ) (π : Fin m → ℝ) : Set ℝ :=
  pricing_objective π '' CuttingStock.patterns W w

/-- If `x` vanishes outside `S'`, then enlarging the active pattern set from `S'` to `S` does not
change the restricted master objective. -/
theorem indexed_master_objective_eq_of_zero_outside
    {S S' : Finset α} {x : α → ℝ}
    (hsubset : S' ⊆ S)
    (hzero : ∀ a ∉ S', x a = 0) :
    indexed_master_objective S x = indexed_master_objective S' x := by
  classical
  have hsum : Finset.sum S' x = Finset.sum S x := by
    refine Finset.sum_subset hsubset ?_
    intro a haS haS'
    exact hzero a haS'
  rw [indexed_master_objective, indexed_master_objective]
  exact hsum.symm

/-- If a vector is feasible for the restricted master problem on `S'`, then it is also feasible
for the master problem on any larger pattern set `S` containing `S'`. -/
theorem indexed_master_feasible_mono
    {S S' : Finset α} {pattern : α → Fin m → ℕ} {b : Fin m → ℝ} {x : α → ℝ}
    (hsubset : S' ⊆ S)
    (hx : indexed_master_feasible S' pattern b x) :
    indexed_master_feasible S pattern b x := by
  classical
  rcases hx with ⟨hcover, hnonneg, hzero⟩
  refine ⟨?_, hnonneg, ?_⟩
  · intro i
    calc
      b i ≤ Finset.sum S' (fun a ↦ (pattern a i : ℝ) * x a) := hcover i
      _ = Finset.sum S (fun a ↦ (pattern a i : ℝ) * x a) := by
        refine Finset.sum_subset hsubset ?_
        intro a haS haS'
        rw [hzero a haS']
        simp
  · intro a haS
    exact hzero a (fun haS' ↦ haS (hsubset haS'))

/-- The weights on `S` induce a finitely supported assignment on the width-bounded pattern
set by summing the weights at indices that carry the same pattern. -/
noncomputable def to_full_assignment
    (S : Finset α) (pattern : α → Fin m → ℕ) (w : Fin m → ℕ) (W : ℕ)
    (hpattern_mem : ∀ a ∈ S, pattern a ∈ CuttingStock.patterns W w)
    (x : α → ℝ) : PatternAssignment w W :=
  Finset.sum S.attach fun a ↦ Finsupp.single ⟨pattern a, hpattern_mem a a.2⟩ (x a)

/-- Evaluating the canonical full assignment induced from `S` collects exactly the coefficients of
those indices in `S` that encode the same cutting pattern. -/
theorem to_full_assignment_apply
    {S : Finset α} {pattern : α → Fin m → ℕ} {w : Fin m → ℕ} {W : ℕ}
    (hpattern_mem : ∀ a ∈ S, pattern a ∈ CuttingStock.patterns W w)
    (x : α → ℝ) (z : CuttingStock.patterns W w) :
    to_full_assignment S pattern w W hpattern_mem x z =
      Finset.sum S.attach fun a ↦ if pattern a = z then x a else 0 := by
  classical
  rw [to_full_assignment, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl ?_
  intro a ha
  by_cases hEq : pattern a = z
  · have hSubtype : (⟨pattern a, hpattern_mem a a.2⟩ : CuttingStock.patterns W w) = z :=
      Subtype.ext hEq
    rw [ite_eq_left hEq, hSubtype, Finsupp.single_eq_same]
  · have hSubtype : (⟨pattern a, hpattern_mem a a.2⟩ : CuttingStock.patterns W w) ≠ z := by
      intro hz
      apply hEq
      exact congrArg Subtype.val hz
    rw [ite_eq_right hEq, Finsupp.single_eq_of_ne' hSubtype]

/-- The induced canonical full assignment has the same objective value as the restricted master
solution on `S`. -/
theorem to_full_assignment_objective
    {S : Finset α} {pattern : α → Fin m → ℕ} {w : Fin m → ℕ} {W : ℕ}
    (hpattern_mem : ∀ a ∈ S, pattern a ∈ CuttingStock.patterns W w)
    (x : α → ℝ) :
    full_master_objective
        (to_full_assignment S pattern w W hpattern_mem x) =
      indexed_master_objective S x := by
  classical
  rw [to_full_assignment]
  rw [show indexed_master_objective S x = Finset.sum S.attach (fun a ↦ x a) by
    simpa [indexed_master_objective] using (Finset.sum_attach S fun a ↦ x a).symm]
  induction S.attach using Finset.induction_on with
  | empty =>
      simp [full_master_objective]
  | insert a t ha ih =>
      simp [Finset.sum_insert, ha, full_master_objective, Finsupp.sum_add_index']
      simpa [full_master_objective] using ih

/-- The full covering sum of the induced canonical assignment agrees with the restricted covering
sum on the finite index family `S`. -/
theorem to_full_assignment_cover_sum
    {S : Finset α} {pattern : α → Fin m → ℕ} {w : Fin m → ℕ} {W : ℕ}
    (hpattern_mem : ∀ a ∈ S, pattern a ∈ CuttingStock.patterns W w)
    (x : α → ℝ) (i : Fin m) :
    (to_full_assignment S pattern w W hpattern_mem x).sum
        (fun z r ↦ (z.1 i : ℝ) * r) =
      Finset.sum S (fun a ↦ (pattern a i : ℝ) * x a) := by
  classical
  rw [to_full_assignment]
  rw [show Finset.sum S (fun a ↦ (pattern a i : ℝ) * x a) =
      Finset.sum S.attach (fun a ↦ (pattern a i : ℝ) * x a) by
    simpa using (Finset.sum_attach S fun a ↦ (pattern a i : ℝ) * x a).symm]
  induction S.attach using Finset.induction_on with
  | empty =>
      simp
  | insert a t ha ih =>
      simp [Finset.sum_insert, ha, Finsupp.sum_add_index', mul_add]
      simpa using ih

/-- A feasible restricted master solution becomes feasible for the full master problem after
aggregating the weights at indices that carry the same pattern. -/
theorem to_full_assignment_feasible
    {S : Finset α} {pattern : α → Fin m → ℕ} {b : Fin m → ℝ}
    {w : Fin m → ℕ} {W : ℕ} {x : α → ℝ}
    (hx : indexed_master_feasible S pattern b x)
    (hpattern_mem : ∀ a ∈ S, pattern a ∈ CuttingStock.patterns W w) :
    full_master_feasible w W b
      (to_full_assignment S pattern w W hpattern_mem x) := by
  classical
  rcases hx with ⟨hcover, hnonneg, _hzero⟩
  refine ⟨?_, ?_⟩
  · intro i
    rw [to_full_assignment_cover_sum hpattern_mem x i]
    exact hcover i
  · intro z
    rw [to_full_assignment_apply hpattern_mem x z]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    split
    · exact hnonneg a
    · exact le_rfl

/-- If the greatest attained pricing value is at most `1` and the dual vector `π` is
coordinatewise nonnegative, then `π` is feasible for the full master dual. -/
theorem full_master_dual_feasible_of_pricing_optimum_le_one
    (w : Fin m → ℕ) (W : ℕ) (π : Fin m → ℝ)
    (zStar : Fin m → ℕ)
    (hzStar :
      IsGreatest
        (full_pricing_objective_values w W π)
        (pricing_objective π zStar))
    (hζ : pricing_objective π zStar ≤ 1)
    (hπ_nonneg : ∀ i, 0 ≤ π i) :
    full_master_dual_feasible w W π := by
  refine ⟨?_, hπ_nonneg⟩
  intro z hz
  have hvalue_mem :
      pricing_objective π z ∈ full_pricing_objective_values w W π := by
    exact ⟨z, hz, rfl⟩
  exact le_trans (hzStar.2 hvalue_mem) hζ

/-- Every feasible pair for the full cutting-stock master problem and its full dual satisfies weak
duality. -/
theorem full_master_weak_duality
    {w : Fin m → ℕ} {W : ℕ} {b : Fin m → ℝ}
    {x : PatternAssignment w W} {π : Fin m → ℝ}
    (hx : full_master_feasible w W b x)
    (hπ : full_master_dual_feasible w W π) :
    master_dual_objective b π ≤ full_master_objective x := by
  rcases hx with ⟨hcover, hx_nonneg⟩
  rcases hπ with ⟨hpricing, hπ_nonneg⟩
  calc
    master_dual_objective b π
      = ∑ i, b i * π i := rfl
    _ ≤ ∑ i, (x.sum (fun z r ↦ (z.1 i : ℝ) * r)) * π i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hcover i) (hπ_nonneg i)
    _ = Finset.sum x.support (fun z ↦ ∑ i, (z.1 i : ℝ) * x z * π i) := by
      simp only [Finsupp.sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = Finset.sum x.support (fun z ↦ ∑ i, π i * (z.1 i : ℝ) * x z) := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        (z.1 i : ℝ) * x z * π i = ((z.1 i : ℝ) * x z) * π i := by rw [mul_assoc]
        _ = π i * ((z.1 i : ℝ) * x z) := by rw [mul_comm]
        _ = π i * (z.1 i : ℝ) * x z := by rw [mul_assoc]
    _ = Finset.sum x.support (fun z ↦ (∑ i, π i * (z.1 i : ℝ)) * x z) := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      simpa [mul_assoc] using
        (Finset.sum_mul Finset.univ (fun i ↦ π i * (z.1 i : ℝ)) (x z)).symm
    _ = x.sum (fun z r ↦ pricing_objective π z * r) := by
      simp [Finsupp.sum, pricing_objective]
    _ ≤ x.sum (fun z r ↦ 1 * r) := by
      refine Finsupp.sum_le_sum ?_
      intro z hz
      exact mul_le_mul_of_nonneg_right (hpricing z z.2) (hx_nonneg z)
    _ = full_master_objective x := by
      simp [full_master_objective, Finsupp.sum]

/-- Suppose the active patterns belong to `CuttingStock.patterns W w`, the greatest attained
pricing value is at most `1`, and the feasible restricted assignment `xBar` has the same
objective value as the nonnegative dual vector `πBar`. Then the aggregate of `xBar` attains
the least objective value of the full cutting-stock linear-programming relaxation. -/
theorem full_master_optimal_of_pricing_value_le_one
    (S' : Finset α) (pattern : α → Fin m → ℕ) (b : Fin m → ℝ)
    (w : Fin m → ℕ) (W : ℕ)
    (xBar : α → ℝ) (πBar : Fin m → ℝ) (zStar : Fin m → ℕ)
    (hxBar_feas : indexed_master_feasible S' pattern b xBar)
    (hπBar_nonneg : ∀ i, 0 ≤ πBar i)
    (hzStar :
      IsGreatest
        (full_pricing_objective_values w W πBar)
        (pricing_objective πBar zStar))
    (hζ : pricing_objective πBar zStar ≤ 1)
    (hstrong :
      indexed_master_objective S' xBar = master_dual_objective b πBar)
    (hpattern_mem : ∀ a ∈ S', pattern a ∈ CuttingStock.patterns W w) :
    IsLeast
      (full_master_objective_values w W b)
      (full_master_objective
        (to_full_assignment S' pattern w W hpattern_mem xBar)) := by
  have hxBar_full : full_master_feasible w W b
      (to_full_assignment S' pattern w W hpattern_mem xBar) :=
    to_full_assignment_feasible hxBar_feas hpattern_mem
  have hπBar_full : full_master_dual_feasible w W πBar :=
    full_master_dual_feasible_of_pricing_optimum_le_one
      w W πBar zStar hzStar hζ hπBar_nonneg
  have hobj_eq :
      full_master_objective
          (to_full_assignment S' pattern w W hpattern_mem xBar) =
        master_dual_objective b πBar := by
    calc
      full_master_objective
          (to_full_assignment S' pattern w W hpattern_mem xBar) =
        indexed_master_objective S' xBar :=
          to_full_assignment_objective hpattern_mem xBar
      _ = master_dual_objective b πBar := hstrong
  refine ⟨?_, ?_⟩
  · refine ⟨to_full_assignment S' pattern w W hpattern_mem xBar, ?_, rfl⟩
    exact hxBar_full
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    calc
      full_master_objective
          (to_full_assignment S' pattern w W hpattern_mem xBar) =
        master_dual_objective b πBar := hobj_eq
      _ ≤ full_master_objective x :=
        full_master_weak_duality hx hπBar_full

/-- Any pricing pattern with value `ζ > 1` has negative reduced cost
`1 - ∑ i, π̄_i z_i^*`; in particular this applies to an optimal pricing solution when the optimal
value satisfies `ζ > 1`. -/
theorem reduced_cost_neg_of_pricing_value_gt_one
    (πBar : Fin m → ℝ) (zStar : Fin m → ℕ)
    (hζ : 1 < pricing_objective πBar zStar) :
    1 - pricing_objective πBar zStar < 0 := by
  simpa using sub_lt_zero.mpr hζ

end CuttingStockColumnGeneration
