/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive cones and conical hulls

A positive cone is a set stable under multiplication by strictly positive
real scalars. The conical hull consists of all such multiples of points in
the original set. The closed conical hull is the smallest closed positive
cone containing that set.

When multiplication by each fixed scalar is continuous, taking the closure
of the conical hull gives the closed conical hull. A nonempty closed positive
cone contains zero when scalar multiplication is continuous.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 6.
-/

@[expose] public section

open scoped Pointwise

universe u

namespace Set

/-- A set is a strictly positive cone when it equals its set of strictly positive real
scalar multiples. -/
def IsPositiveCone {X : Type u} [SMul ℝ X] (K : Set X) : Prop :=
  K = (Set.Ioi (0 : ℝ) : Set ℝ) • K

/-- Strictly positive conicity is equivalent to equality with the set of strictly positive
real scalar multiples. -/
theorem isPositiveCone_iff_eq_pos_smul {X : Type u} [SMul ℝ X] {K : Set X} :
    IsPositiveCone K ↔ K = (Set.Ioi (0 : ℝ) : Set ℝ) • K :=
  Iff.rfl

section

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- An arbitrary intersection of strictly positive cones is a strictly positive cone. -/
lemma isPositiveCone_sInter {S : Set (Set X)} (hS : ∀ K ∈ S, IsPositiveCone K) :
    IsPositiveCone (⋂₀ S) := by
  rw [isPositiveCone_iff_eq_pos_smul]
  refine Subset.antisymm ?_ ?_
  · -- The unit scalar shows that every point of the intersection is already a positive multiple.
    intro x hx
    have hone : (1 : ℝ) ∈ Ioi (0 : ℝ) := by
      simp
    have hEq : (1 : ℝ) • x = x := by
      simp
    exact Set.mem_smul.mpr ⟨1, hone, x, hx, hEq⟩
  · -- Unpack a positive multiple of a point in the intersection and check each set separately.
    intro x hx
    rcases Set.mem_smul.mp hx with ⟨a, ha, y, hy, hEq⟩
    rw [← hEq]
    refine Set.mem_sInter.mpr ?_
    intro K hK
    have hyK : y ∈ K := (Set.mem_sInter.mp hy) K hK
    have hconeK : IsPositiveCone K := hS K hK
    have hmem : a • y ∈ (Ioi (0 : ℝ) : Set ℝ) • K := by
      have hEq' : a • y = a • y := rfl
      exact Set.mem_smul.mpr ⟨a, ha, y, hyK, hEq'⟩
    exact (isPositiveCone_iff_eq_pos_smul.mp hconeK).symm ▸ hmem

/-- The conical hull of `C` is the intersection of all strictly positive cones containing
`C`, hence the smallest strictly positive cone containing `C`. -/
def conicalHull (C : Set X) : Set X :=
  sInter {K : Set X | IsPositiveCone K ∧ C ⊆ K}

-- Proof sketch: if `x ∈ C`, then `x` belongs to every cone `K` with `C ⊆ K`; therefore `x`
-- belongs to the intersection defining the conical hull of `C`.
/-- Every set is contained in its conical hull. -/
theorem subset_conicalHull (C : Set X) :
    C ⊆ conicalHull C := by
  -- A point of `C` belongs to every cone in the defining intersection.
  refine Set.subset_sInter ?_
  intro K hK
  exact hK.2

-- Proof sketch: apply stability under arbitrary intersections to the family of strictly positive
-- cones containing `C`.
/-- The conical hull of a set is a strictly positive cone. -/
theorem isCone_conicalHull (C : Set X) :
    IsPositiveCone (conicalHull C) := by
  -- The defining family consists entirely of cones, so the generic `sInter` lemma applies.
  simpa [conicalHull] using
    (isPositiveCone_sInter
      (S := {K : Set X | IsPositiveCone K ∧ C ⊆ K})
      (fun K hK ↦ hK.1))

-- A strictly positive cone containing `C` belongs to the family defining the intersection.
/-- The conical hull is contained in every strictly positive cone that contains the original set. -/
theorem conicalHull_min {C K : Set X} (hK : IsPositiveCone K) (hCK : C ⊆ K) :
    conicalHull C ⊆ K := by
  -- The witness `K` belongs to the defining family of the intersection.
  have hmem : K ∈ {K : Set X | IsPositiveCone K ∧ C ⊆ K} := And.intro hK hCK
  simpa [conicalHull] using
    (Set.sInter_subset_of_mem hmem : sInter {K : Set X | IsPositiveCone K ∧ C ⊆ K} ⊆ K)

/-- The set of strictly positive real multiples of any set is a strictly positive cone. -/
lemma isPositiveCone_pos_smul (C : Set X) :
    IsPositiveCone ((Ioi (0 : ℝ) : Set ℝ) • C) := by
  rw [isPositiveCone_iff_eq_pos_smul]
  -- One inclusion uses the unit scalar, and the other multiplies two positive scalars.
  refine Subset.antisymm ?_ ?_
  · intro x hx
    exact Set.mem_smul.mpr ⟨1, by simp, x, hx, by simp⟩
  · intro x hx
    rcases Set.mem_smul.mp hx with ⟨a, ha, y, hy, rfl⟩
    rcases Set.mem_smul.mp hy with ⟨b, hb, z, hz, rfl⟩
    exact Set.mem_smul.mpr
      ⟨a * b, mem_Ioi.mpr (mul_pos (mem_Ioi.mp ha) (mem_Ioi.mp hb)), z, hz, by rw [smul_smul]⟩

/-- A strictly positive cone is stable under multiplication by any strictly positive scalar. -/
lemma IsPositiveCone.smul_subset {K : Set X} (hK : IsPositiveCone K) {a : ℝ} (ha : 0 < a) :
    a • K ⊆ K := by
  intro x hx
  rcases Set.mem_smul_set.mp hx with ⟨y, hy, rfl⟩
  have hx' : a • y ∈ (Ioi (0 : ℝ) : Set ℝ) • K :=
    Set.mem_smul.mpr ⟨a, ha, y, hy, rfl⟩
  exact (isPositiveCone_iff_eq_pos_smul.mp hK).symm ▸ hx'

/-- The conical hull of a set consists exactly of the strictly positive real multiples
of its points. -/
theorem conicalHull_eq_pos_smul (C : Set X) :
    conicalHull C = (Ioi (0 : ℝ) : Set ℝ) • C := by
  refine Subset.antisymm ?_ ?_
  · -- The strictly positive multiples form a cone containing `C`.
    exact conicalHull_min (isPositiveCone_pos_smul C) fun x hx ↦
      Set.mem_smul.mpr ⟨1, by simp, x, hx, by simp⟩
  · -- The conical hull contains `C` and is stable under positive scaling.
    intro x hx
    rcases Set.mem_smul.mp hx with ⟨a, ha, y, hy, rfl⟩
    exact (isCone_conicalHull C).smul_subset ha <|
      Set.smul_mem_smul_set (subset_conicalHull C hy)

end

section

variable {X : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The closed conical hull of a set is the intersection of all closed strictly positive cones
containing it. -/
def closedConicalHull (C : Set X) : Set X :=
  sInter {K : Set X | IsPositiveCone K ∧ IsClosed K ∧ C ⊆ K}

-- Proof sketch: if `x ∈ C`, then `x` belongs to every closed cone `K` containing `C`; hence `x`
-- belongs to the intersection defining `closedConicalHull C`.
/-- Every set is contained in its closed conical hull. -/
theorem subset_closedConicalHull (C : Set X) :
    C ⊆ closedConicalHull C := by
  -- A point of `C` belongs to every closed cone in the defining family.
  refine Set.subset_sInter ?_
  intro K hK
  exact hK.2.2

-- Proof sketch: intersections of closed sets are closed, and every set in the defining family of
-- `closedConicalHull C` is closed by construction.
/-- The closed conical hull is a closed set. -/
theorem isClosed_closedConicalHull (C : Set X) :
    IsClosed (closedConicalHull C) := by
  -- Closedness is inherited pointwise from the defining intersection family.
  refine isClosed_sInter ?_
  intro K hK
  exact hK.2.1

-- Proof sketch: apply stability under arbitrary intersections to the family of closed
-- strictly positive cones containing `C`.
/-- The closed conical hull of a set is a strictly positive cone. -/
theorem isCone_closedConicalHull (C : Set X) :
    IsPositiveCone (closedConicalHull C) := by
  -- The closed defining family is still a family of cones, so reuse `isPositiveCone_sInter`.
  simpa [closedConicalHull] using
    (isPositiveCone_sInter
      (S := {K : Set X | IsPositiveCone K ∧ IsClosed K ∧ C ⊆ K})
      (fun K hK ↦ hK.1))

-- Proof sketch: `closedConicalHull C` is defined as the intersection of all closed cones
-- containing `C`, so it is contained in any specific closed cone `K` containing `C`.
/-- The closed conical hull is contained in every closed strictly positive cone that contains
the original set. -/
theorem closedConicalHull_min {C K : Set X} (hKcone : IsPositiveCone K) (hKclosed : IsClosed K)
    (hCK : C ⊆ K) :
    closedConicalHull C ⊆ K := by
  -- The witness `K` belongs to the defining family of closed cones containing `C`.
  have hmem : K ∈ {K : Set X | IsPositiveCone K ∧ IsClosed K ∧ C ⊆ K} :=
    And.intro hKcone (And.intro hKclosed hCK)
  simpa [closedConicalHull] using
    (Set.sInter_subset_of_mem hmem :
      sInter {K : Set X | IsPositiveCone K ∧ IsClosed K ∧ C ⊆ K} ⊆ K)

/-- A nonempty closed strictly positive cone contains the origin: positive scalar multiples of
any of its points converge to zero as the scalar tends to zero. -/
theorem zero_mem_of_nonempty_of_isClosed_of_isPositiveCone [ContinuousSMul ℝ X]
    {C : Set X} (hne : C.Nonempty) (hclosed : IsClosed C) (hcone : IsPositiveCone C) :
    (0 : X) ∈ C := by
  obtain ⟨x, hx⟩ := hne
  have hlimit :
      Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / n) • x) Filter.atTop (nhds (0 : X)) := by
    simpa only [zero_smul] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).smul_const x
  apply hclosed.mem_of_tendsto hlimit
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hn)
  exact hcone.smul_subset (one_div_pos.mpr hn_pos) (Set.smul_mem_smul_set hx)

variable [ContinuousConstSMul ℝ X]

/-- The closure of a strictly positive cone is a strictly positive cone when multiplication
by each fixed scalar is continuous. -/
lemma IsPositiveCone.closure {K : Set X} (hK : IsPositiveCone K) :
    IsPositiveCone (_root_.closure K) := by
  rw [isPositiveCone_iff_eq_pos_smul]
  -- The unit scalar gives one inclusion, and continuity transports scaling through closure.
  refine Subset.antisymm ?_ ?_
  · intro x hx
    exact Set.mem_smul.mpr ⟨1, by simp, x, hx, by simp⟩
  · calc
      (Ioi (0 : ℝ) : Set ℝ) • _root_.closure K ⊆
          _root_.closure ((Ioi (0 : ℝ) : Set ℝ) • K) :=
        set_smul_closure_subset _ _
      _ = _root_.closure K := by rw [← isPositiveCone_iff_eq_pos_smul.mp hK]

/-- The closure of the conical hull of a set is its closed conical hull when multiplication
by each fixed scalar is continuous. -/
theorem closure_conicalHull_eq_closedConicalHull (C : Set X) :
    closure (conicalHull C) = closedConicalHull C := by
  refine Subset.antisymm ?_ ?_
  · -- The closed conical hull contains the conical hull and hence its closure.
    exact closure_minimal
      (conicalHull_min (isCone_closedConicalHull C) (subset_closedConicalHull C))
      (isClosed_closedConicalHull C)
  · -- The closure of the conical hull is itself a closed cone containing `C`.
    exact closedConicalHull_min (isCone_conicalHull C).closure isClosed_closure
      ((subset_conicalHull C).trans subset_closure)

end

end Set

namespace Submodule

/-- The carrier of a real submodule equals its set of strictly positive real scalar multiples. -/
theorem isPositiveCone_coe {X : Type u} [AddCommMonoid X] [Module ℝ X]
    (K : Submodule ℝ X) : Set.IsPositiveCone (K : Set X) := by
  rw [Set.isPositiveCone_iff_eq_pos_smul]
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact Set.mem_smul.mpr ⟨1, by simp, x, hx, by simp⟩
  · intro x hx
    rcases Set.mem_smul.mp hx with ⟨a, _, y, hy, rfl⟩
    exact K.smul_mem a hy

end Submodule
