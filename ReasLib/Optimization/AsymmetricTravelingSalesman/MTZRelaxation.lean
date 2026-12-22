/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Fin.DirectedPair
public import ReasLib.Optimization.NetworkFlow.Circulation
public import Mathlib.LinearAlgebra.Matrix.Defs
import ReasLib.Optimization.Farkas
import ReasLib.Set.FunctionLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subtour and Miller–Tucker–Zemlin relaxations

On a loopless complete digraph, both relaxations impose nonnegative arc
coordinates and unit incoming and outgoing degrees. The subtour
polyhedron bounds the internal arc sum of each nonempty proper vertex
subset. The Miller–Tucker–Zemlin polyhedron uses vertex potentials
with constraints relative to a distinguished root.

Every subtour-feasible arc vector extends to a feasible potential vector.
The proof writes the potential constraints as a system of difference
inequalities and uses Farkas' lemma. Nonnegative multipliers that
annihilate the coefficient matrix are circulations, so the required
inequality follows by checking simple directed circuits.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.3.1.
-/

open scoped BigOperators Matrix

noncomputable section

public section

namespace AsymmetricTravelingSalesmanProblem.MTZRelaxation

open NetworkFlow

/-- The `x`-coordinate space indexed by the directed arcs of the loopless complete digraph on
`Fin n`. -/
abbrev ArcCoords (n : ℕ) := Fin.DirectedPair n → ℝ

/-- The MTZ potential coordinates indexed by the vertices of `Fin n`. -/
abbrev PotentialCoords (n : ℕ) := Fin n → ℝ

/-- The arcs whose tail and head both lie in the vertex subset `S`. -/
@[expose]
def internalArcs {n : ℕ} (S : Finset (Fin n)) : Finset (Fin.DirectedPair n) :=
  Finset.univ.filter fun a ↦ Fin.DirectedPair.tail a ∈ S ∧ Fin.DirectedPair.head a ∈ S

/-- The common degree and nonnegativity constraints used by the subtour and MTZ formulations of
the asymmetric traveling salesman problem. -/
@[expose]
def degreeConstraints {n : ℕ} (x : ArcCoords n) : Prop :=
  (∀ v : Fin n, flowAt Fin.DirectedPair.tail x v = 1) ∧
    (∀ v : Fin n, flowAt Fin.DirectedPair.head x v = 1) ∧
      ∀ a : Fin.DirectedPair n, 0 ≤ x a

/-- The subtour-elimination polyhedron: arc-vectors satisfying the degree constraints and every
proper nonempty subtour inequality `x(A(S)) ≤ |S| - 1`. -/
@[expose]
def subtourPolyhedron (n : ℕ) : Set (ArcCoords n) :=
  {x | degreeConstraints x ∧
    ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
      Finset.sum (internalArcs S) x ≤ (S.card - 1 : ℝ)}

/-- Membership in `subtourPolyhedron n` is exactly the degree system together with all proper
nonempty subtour inequalities. -/
theorem mem_subtourPolyhedron_iff
    {n : ℕ}
    {x : ArcCoords n} :
    x ∈ subtourPolyhedron n ↔
      degreeConstraints x ∧
        ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
          Finset.sum (internalArcs S) x ≤ (S.card - 1 : ℝ) := by
  -- This is just the defining expansion of `subtourPolyhedron`.
  rfl

/-- The Miller-Tucker-Zemlin polyhedron: arc-vectors `x` together with vertex potentials `u`
satisfying the degree constraints, the normalization at the distinguished root, the bounds
`1 ≤ u_i ≤ n - 1` away from the root, and the MTZ arc inequalities. -/
@[expose]
def mtzPolyhedron {n : ℕ} (root : Fin n) : Set (ArcCoords n × PotentialCoords n) :=
  {xu | degreeConstraints xu.1 ∧
    xu.2 root = 0 ∧
      (∀ v : Fin n, v ≠ root → 1 ≤ xu.2 v ∧ xu.2 v ≤ (n - 1 : ℝ)) ∧
        ∀ a : Fin.DirectedPair n, Fin.DirectedPair.tail a ≠ root → Fin.DirectedPair.head a ≠ root →
          xu.2 (Fin.DirectedPair.tail a) - xu.2 (Fin.DirectedPair.head a) + (n : ℝ) * xu.1 a ≤ (n - 1 : ℝ)}

/-- Membership in `mtzPolyhedron root` is exactly the conjunction of the degree constraints,
the root normalization, the vertex-potential bounds, and the MTZ arc inequalities. -/
theorem mem_mtzPolyhedron_iff
    {n : ℕ}
    {root : Fin n}
    {xu : ArcCoords n × PotentialCoords n} :
    xu ∈ mtzPolyhedron root ↔
      degreeConstraints xu.1 ∧
        xu.2 root = 0 ∧
          (∀ v : Fin n, v ≠ root → 1 ≤ xu.2 v ∧ xu.2 v ≤ (n - 1 : ℝ)) ∧
            (∀ a : Fin.DirectedPair n, Fin.DirectedPair.tail a ≠ root → Fin.DirectedPair.head a ≠ root →
              xu.2 (Fin.DirectedPair.tail a) - xu.2 (Fin.DirectedPair.head a) + (n : ℝ) * xu.1 a ≤ (n - 1 : ℝ)) := by
  -- This is just the defining expansion of `mtzPolyhedron`.
  rfl

/-- The nonroot vertices relative to the distinguished vertex `root`. -/
abbrev NonrootVertex {n : ℕ} (root : Fin n) := {v : Fin n // v ≠ root}

/-- Restrict a full MTZ potential to the nonroot vertices. -/
@[expose]
def restrictNonrootPotential
    {n : ℕ} (root : Fin n) (u : PotentialCoords n) :
    NonrootVertex root → ℝ :=
  fun v ↦ u v.1

/-- Extend a nonroot potential by setting the root potential equal to `0`. -/
@[expose]
def extendNonrootPotential
    {n : ℕ} (root : Fin n) (z : NonrootVertex root → ℝ) :
    PotentialCoords n :=
  fun v ↦ if h : v = root then 0 else z ⟨v, h⟩

/-- The omitted-root extension sends `root` to `0`. -/
theorem extendNonrootPotential_apply_root
    {n : ℕ} (root : Fin n) (z : NonrootVertex root → ℝ) :
    extendNonrootPotential root z root = 0 := by
  -- The defining `if` picks the normalized root branch.
  simp [extendNonrootPotential]

/-- Away from `root`, the extension agrees with the omitted-root data. -/
theorem extendNonrootPotential_apply_of_ne
    {n : ℕ} {root v : Fin n} (z : NonrootVertex root → ℝ) (hv : v ≠ root) :
    extendNonrootPotential root z v = z ⟨v, hv⟩ := by
  -- The defining `if` picks the nonroot branch.
  simp [extendNonrootPotential, hv]

/-- Restricting the extension recovers the original omitted-root
potential. -/
theorem restrictNonrootPotential_extendNonrootPotential
    {n : ℕ} (root : Fin n) (z : NonrootVertex root → ℝ) :
    restrictNonrootPotential root (extendNonrootPotential root z) = z := by
  -- Both functions agree pointwise on every nonroot vertex.
  funext v
  simp [restrictNonrootPotential, extendNonrootPotential, v.2]

/-- The canonical arc from `root` to a nonroot vertex. -/
@[expose]
def rootToNonrootArc
    {n : ℕ} (root : Fin n) (v : NonrootVertex root) :
    Fin.DirectedPair n :=
  ⟨(root, v.1), fun h ↦ v.2 h.symm⟩

/-- The canonical arc from a nonroot vertex to `root`. -/
@[expose]
def nonrootToRootArc
    {n : ℕ} (root : Fin n) (v : NonrootVertex root) :
    Fin.DirectedPair n :=
  ⟨(v.1, root), v.2⟩

/-- The omitted-root incidence matrix whose rows are arcs and whose
columns are the nonroot vertices. -/
@[expose]
def augmentedMtzMatrix
    {n : ℕ} (root : Fin n) :
    Matrix (Fin.DirectedPair n) (NonrootVertex root) ℝ :=
  fun a v ↦
    (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) -
      (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0)

/-- The right-hand side of the omitted-root MTZ system. Root-outgoing rows
encode `1 ≤ z`, root-incoming rows encode `z ≤ n - 1`, and the remaining rows encode the usual MTZ
arc inequalities. -/
@[expose]
def augmentedMtzRhs
    {n : ℕ} (root : Fin n) (x : ArcCoords n) :
    Fin.DirectedPair n → ℝ :=
  fun a ↦
    if Fin.DirectedPair.tail a = root then
      (-1 : ℝ)
    else
      (n - 1 : ℝ) - if Fin.DirectedPair.head a = root then 0 else (n : ℝ) * x a

/-- Summing the tail-indicator column recovers the omitted-root extension
at the tail endpoint. -/
private theorem sum_tailIndicator_mul_eq_extendNonrootPotential
    {n : ℕ} {root : Fin n}
    (z : NonrootVertex root → ℝ) (a : Fin.DirectedPair n) :
    ∑ v : NonrootVertex root, (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) * z v =
      extendNonrootPotential root z (Fin.DirectedPair.tail a) := by
  classical
  by_cases htail : Fin.DirectedPair.tail a = root
  · -- If the tail is `root`, every indicator term vanishes and so does the extension.
    have hzero : ∀ v : NonrootVertex root, Fin.DirectedPair.tail a ≠ v.1 := by
      intro v
      simpa [htail, eq_comm] using v.2
    have hsum :
        ∑ v : NonrootVertex root, (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) * z v = 0 := by
      refine Finset.sum_eq_zero ?_
      intro v hv
      simp [hzero v]
    simpa [extendNonrootPotential, htail] using hsum
  · -- If the tail is nonroot, only the matching subtype contributes to the sum.
    let vtail : NonrootVertex root := ⟨Fin.DirectedPair.tail a, htail⟩
    have hsingle :
        ∑ v : NonrootVertex root, (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) * z v = z vtail := by
      rw [Finset.sum_eq_single vtail]
      · simp [vtail]
      · intro v hv hne
        have hneq : Fin.DirectedPair.tail a ≠ v.1 := by
          intro hval
          apply hne
          exact Subtype.ext (by simpa [vtail] using hval.symm)
        simp [hneq]
      · simp [vtail]
    rw [hsingle]
    simp [extendNonrootPotential, htail, vtail]

/-- Summing the head-indicator column recovers the omitted-root extension
at the head endpoint. -/
private theorem sum_headIndicator_mul_eq_extendNonrootPotential
    {n : ℕ} {root : Fin n}
    (z : NonrootVertex root → ℝ) (a : Fin.DirectedPair n) :
    ∑ v : NonrootVertex root, (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0) * z v =
      extendNonrootPotential root z (Fin.DirectedPair.head a) := by
  classical
  by_cases hhead : Fin.DirectedPair.head a = root
  · -- If the head is `root`, every indicator term vanishes and so does the extension.
    have hzero : ∀ v : NonrootVertex root, Fin.DirectedPair.head a ≠ v.1 := by
      intro v
      simpa [hhead, eq_comm] using v.2
    have hsum :
        ∑ v : NonrootVertex root, (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0) * z v = 0 := by
      refine Finset.sum_eq_zero ?_
      intro v hv
      simp [hzero v]
    simpa [extendNonrootPotential, hhead] using hsum
  · -- If the head is nonroot, only the matching subtype contributes to the sum.
    let vhead : NonrootVertex root := ⟨Fin.DirectedPair.head a, hhead⟩
    have hsingle :
        ∑ v : NonrootVertex root, (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0) * z v = z vhead := by
      rw [Finset.sum_eq_single vhead]
      · simp [vhead]
      · intro v hv hne
        have hneq : Fin.DirectedPair.head a ≠ v.1 := by
          intro hval
          apply hne
          exact Subtype.ext (by simpa [vhead] using hval.symm)
        simp [hneq]
      · simp [vhead]
    rw [hsingle]
    simp [extendNonrootPotential, hhead, vhead]

/-- Each row of the omitted-root incidence matrix evaluates to the
difference of the extended potentials at the tail and head endpoints. -/
theorem augmentedMtzMatrix_mulVec_apply
    {n : ℕ} {root : Fin n}
    (z : NonrootVertex root → ℝ) (a : Fin.DirectedPair n) :
    (augmentedMtzMatrix root *ᵥ z) a =
      extendNonrootPotential root z (Fin.DirectedPair.tail a) -
        extendNonrootPotential root z (Fin.DirectedPair.head a) := by
  -- Expand the row action and separate the tail and head indicator sums.
  calc
    (augmentedMtzMatrix root *ᵥ z) a
        = ∑ v : NonrootVertex root,
            ((if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) -
                (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0)) * z v := by
            simp [augmentedMtzMatrix, Matrix.mulVec, dotProduct]
    _ = ∑ v : NonrootVertex root,
          ((if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) * z v -
            (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0) * z v) := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            rw [sub_mul]
    _ = ∑ v : NonrootVertex root, (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) * z v -
          ∑ v : NonrootVertex root, (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0) * z v := by
            rw [Finset.sum_sub_distrib]
    _ = extendNonrootPotential root z (Fin.DirectedPair.tail a) -
          extendNonrootPotential root z (Fin.DirectedPair.head a) := by
            rw [sum_tailIndicator_mul_eq_extendNonrootPotential,
              sum_headIndicator_mul_eq_extendNonrootPotential]

/-- The omitted-root MTZ witness is exactly the feasibility of the native
augmented arc system. -/
theorem existsNonrootPotential_iff_augmentedMtzSystem
    {n : ℕ}
    {root : Fin n}
    {x : ArcCoords n} :
    (∃ z : NonrootVertex root → ℝ,
      (∀ v : NonrootVertex root, 1 ≤ z v ∧ z v ≤ (n - 1 : ℝ)) ∧
        (∀ a : Fin.DirectedPair n, Fin.DirectedPair.tail a ≠ root → Fin.DirectedPair.head a ≠ root →
          extendNonrootPotential root z (Fin.DirectedPair.tail a) -
              extendNonrootPotential root z (Fin.DirectedPair.head a) +
                (n : ℝ) * x a ≤
            (n - 1 : ℝ))) ↔
      ∃ z : NonrootVertex root → ℝ, augmentedMtzMatrix root *ᵥ z ≤ augmentedMtzRhs root x := by
  constructor
  · rintro ⟨z, hz_bounds, hz_arcs⟩
    refine ⟨z, ?_⟩
    intro a
    -- Match each row with the corresponding MTZ bound or arc inequality.
    by_cases htail : Fin.DirectedPair.tail a = root
    · have hhead : Fin.DirectedPair.head a ≠ root := Fin.DirectedPair.head_ne_of_tail_eq htail
      let vhead : NonrootVertex root := ⟨Fin.DirectedPair.head a, hhead⟩
      have hbound : 1 ≤ z vhead := (hz_bounds vhead).1
      have hrow : -z vhead ≤ (-1 : ℝ) := by
        linarith
      simpa [augmentedMtzRhs, htail, augmentedMtzMatrix_mulVec_apply,
        extendNonrootPotential_apply_root, extendNonrootPotential_apply_of_ne, vhead, hhead] using
        hrow
    · by_cases hhead : Fin.DirectedPair.head a = root
      · let vtail : NonrootVertex root := ⟨Fin.DirectedPair.tail a, htail⟩
        have hbound : z vtail ≤ (n - 1 : ℝ) := (hz_bounds vtail).2
        simpa [augmentedMtzRhs, htail, hhead, augmentedMtzMatrix_mulVec_apply,
          extendNonrootPotential_apply_root, extendNonrootPotential_apply_of_ne, vtail] using
          hbound
      · have harc :
          extendNonrootPotential root z (Fin.DirectedPair.tail a) -
              extendNonrootPotential root z (Fin.DirectedPair.head a) ≤
            (n - 1 : ℝ) - (n : ℝ) * x a := by
          linarith [hz_arcs a htail hhead]
        simpa [augmentedMtzRhs, htail, hhead, augmentedMtzMatrix_mulVec_apply] using harc
  · rintro ⟨z, hz_system⟩
    refine ⟨z, ?_, ?_⟩
    · intro v
      -- The root-outgoing and root-incoming rows recover the lower and upper bounds.
      have hlower :=
        hz_system (rootToNonrootArc root v)
      have hupper :=
        hz_system (nonrootToRootArc root v)
      have hlower' : 1 ≤ z v := by
        have hrow :
            extendNonrootPotential root z (Fin.DirectedPair.tail (rootToNonrootArc root v)) -
                extendNonrootPotential root z (Fin.DirectedPair.head (rootToNonrootArc root v)) ≤
              augmentedMtzRhs root x (rootToNonrootArc root v) := by
          simpa [augmentedMtzMatrix_mulVec_apply] using hlower
        have htail_arc : Fin.DirectedPair.tail (rootToNonrootArc root v) = root := by
          rfl
        have hhead_arc : Fin.DirectedPair.head (rootToNonrootArc root v) = v.1 := by
          rfl
        rw [htail_arc, hhead_arc] at hrow
        rw [extendNonrootPotential_apply_root] at hrow
        have hhead_eval : extendNonrootPotential root z v.1 = z v := by
          simpa using extendNonrootPotential_apply_of_ne (root := root) (v := v.1) z v.2
        rw [hhead_eval] at hrow
        have hrhs_eval :
            augmentedMtzRhs root x (rootToNonrootArc root v) = (-1 : ℝ) := by
          simp [augmentedMtzRhs, htail_arc]
        rw [hrhs_eval] at hrow
        have hrow' : -z v ≤ (-1 : ℝ) := by
          simpa using hrow
        linarith
      have hupper' : z v ≤ (n - 1 : ℝ) := by
        have hrow :
            extendNonrootPotential root z (Fin.DirectedPair.tail (nonrootToRootArc root v)) -
                extendNonrootPotential root z (Fin.DirectedPair.head (nonrootToRootArc root v)) ≤
              augmentedMtzRhs root x (nonrootToRootArc root v) := by
          simpa [augmentedMtzMatrix_mulVec_apply] using hupper
        have htail_arc : Fin.DirectedPair.tail (nonrootToRootArc root v) = v.1 := by
          rfl
        have hhead_arc : Fin.DirectedPair.head (nonrootToRootArc root v) = root := by
          rfl
        rw [htail_arc, hhead_arc] at hrow
        have htail_eval : extendNonrootPotential root z v.1 = z v := by
          simpa using extendNonrootPotential_apply_of_ne (root := root) (v := v.1) z v.2
        rw [htail_eval, extendNonrootPotential_apply_root] at hrow
        have hrhs_eval :
            augmentedMtzRhs root x (nonrootToRootArc root v) = (n - 1 : ℝ) := by
          simp [augmentedMtzRhs, htail_arc, hhead_arc, v.2]
        rw [hrhs_eval] at hrow
        simpa using hrow
      constructor
      · exact hlower'
      · exact hupper'
    · intro a htail hhead
      -- A nonroot-to-nonroot row is exactly the standard MTZ arc inequality.
      have hrow := hz_system a
      have hrow' :
          extendNonrootPotential root z (Fin.DirectedPair.tail a) -
              extendNonrootPotential root z (Fin.DirectedPair.head a) ≤
            (n - 1 : ℝ) - (n : ℝ) * x a := by
        simpa [augmentedMtzRhs, htail, hhead, augmentedMtzMatrix_mulVec_apply] using hrow
      linarith

/-- Projecting `mtzPolyhedron root` is equivalent to keeping the degree
constraints and choosing omitted-root potentials satisfying the MTZ bounds and arc inequalities. -/
theorem mem_image_fst_mtzPolyhedron_iff_existsNonrootPotential
    {n : ℕ}
    {root : Fin n}
    {x : ArcCoords n} :
    x ∈ Prod.fst '' mtzPolyhedron root ↔
      degreeConstraints x ∧
        ∃ z : NonrootVertex root → ℝ,
          (∀ v : NonrootVertex root, 1 ≤ z v ∧ z v ≤ (n - 1 : ℝ)) ∧
            (∀ a : Fin.DirectedPair n, Fin.DirectedPair.tail a ≠ root → Fin.DirectedPair.head a ≠ root →
              extendNonrootPotential root z (Fin.DirectedPair.tail a) -
                  extendNonrootPotential root z (Fin.DirectedPair.head a) +
                    (n : ℝ) * x a ≤
                (n - 1 : ℝ)) := by
  rw [mem_image_fst_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [mem_mtzPolyhedron_iff] at hu
    rcases hu with ⟨hxdeg, hroot, hbounds, harcs⟩
    refine ⟨hxdeg, restrictNonrootPotential root u, ?_, ?_⟩
    · -- Restrict the full MTZ bounds to the nonroot coordinates.
      intro v
      exact hbounds v.1 v.2
    · -- The arc inequalities are already stated on the full potential and survive restriction.
      intro a htail hhead
      simpa [restrictNonrootPotential, extendNonrootPotential, htail, hhead] using
        harcs a htail hhead
  · rintro ⟨hxdeg, z, hz_bounds, hz_arcs⟩
    refine ⟨extendNonrootPotential root z, ?_⟩
    -- Package the omitted-root data back into the defining MTZ conjunction.
    rw [mem_mtzPolyhedron_iff]
    refine ⟨hxdeg, ?_, ?_, ?_⟩
    · -- The omitted-root extension is normalized by construction.
      exact extendNonrootPotential_apply_root root z
    · -- The nonroot branch of the extension inherits the stored bounds verbatim.
      intro v hv
      simpa [extendNonrootPotential, hv] using hz_bounds ⟨v, hv⟩
    · -- The same extension also restores the MTZ arc inequalities.
      intro a htail hhead
      exact hz_arcs a htail hhead

/-- Projected MTZ membership is equivalent to the degree constraints and feasibility of the
augmented MTZ system under the given finite arc and nonroot-vertex reindexings. -/
theorem mem_image_fst_mtzPolyhedron_iff_finAugmentedArcSystem
    {n : ℕ}
    {root : Fin n}
    {x : ArcCoords n}
    (eArc : Fin.DirectedPair n ≃ Fin (Fintype.card (Fin.DirectedPair n)))
    (ePot : NonrootVertex root ≃ Fin (Fintype.card (NonrootVertex root))) :
    x ∈ Prod.fst '' mtzPolyhedron root ↔
      degreeConstraints x ∧
        ∃ z : Fin (Fintype.card (NonrootVertex root)) → ℝ,
          (augmentedMtzMatrix root).reindex eArc ePot *ᵥ z ≤
            augmentedMtzRhs root x ∘ eArc.symm := by
  rw [mem_image_fst_mtzPolyhedron_iff_existsNonrootPotential,
    existsNonrootPotential_iff_augmentedMtzSystem]
  exact and_congr_right fun _ ↦
    (exists_solution_reindex_iff eArc ePot (augmentedMtzMatrix root)
      (augmentedMtzRhs root x)).symm

/-- Summing a tail-indicator against an arc vector recovers the outgoing
flow at that vertex. -/
private theorem sum_mul_tailIndicator_eq_outgoingFlow
    {n : ℕ} {root : Fin n}
    (u : ArcCoords n) (v : NonrootVertex root) :
    ∑ a : Fin.DirectedPair n, u a * (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) =
      flowAt Fin.DirectedPair.tail u v.1 := by
  -- Expanding `flowAt` turns the indicator-weighted total into the filtered outgoing sum.
  rw [NetworkFlow.flowAt_def, NetworkFlow.arcsAt, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : Fin.DirectedPair.tail a = v.1 <;> simp [ha]

/-- Summing a head-indicator against an arc vector recovers the incoming
flow at that vertex. -/
private theorem sum_mul_headIndicator_eq_incomingFlow
    {n : ℕ} {root : Fin n}
    (u : ArcCoords n) (v : NonrootVertex root) :
    ∑ a : Fin.DirectedPair n, u a * (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0) =
      flowAt Fin.DirectedPair.head u v.1 := by
  -- Expanding `flowAt` turns the indicator-weighted total into the filtered incoming sum.
  rw [NetworkFlow.flowAt_def, NetworkFlow.arcsAt, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : Fin.DirectedPair.head a = v.1 <;> simp [ha]

/-- A vector left-annihilates the augmented MTZ matrix exactly when it satisfies flow
conservation at every nonroot vertex. -/
theorem vecMul_augmentedMtzMatrix_eq_zero_iff
    {n : ℕ} {root : Fin n} {u : ArcCoords n} :
    u ᵥ* augmentedMtzMatrix root = 0 ↔
      ∀ v : NonrootVertex root, flowAt Fin.DirectedPair.head u v.1 = flowAt Fin.DirectedPair.tail u v.1 := by
  constructor
  · intro hu v
    -- Read the zero column equation as outgoing minus incoming flow at the chosen nonroot vertex.
    have hv : (u ᵥ* augmentedMtzMatrix root) v = 0 := congrFun hu v
    have hcolumn :
        (u ᵥ* augmentedMtzMatrix root) v =
          flowAt Fin.DirectedPair.tail u v.1 - flowAt Fin.DirectedPair.head u v.1 := by
      calc
        (u ᵥ* augmentedMtzMatrix root) v
            = ∑ a : Fin.DirectedPair n,
                u a *
                  (((if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) -
                      (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0))) := by
                simp [Matrix.vecMul, dotProduct, augmentedMtzMatrix]
        _ = ∑ a : Fin.DirectedPair n,
              (u a * (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) -
                u a * (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              ring
        _ = (∑ a : Fin.DirectedPair n, u a * (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0)) -
              ∑ a : Fin.DirectedPair n, u a * (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0) := by
              rw [Finset.sum_sub_distrib]
        _ = flowAt Fin.DirectedPair.tail u v.1 - flowAt Fin.DirectedPair.head u v.1 := by
              rw [sum_mul_tailIndicator_eq_outgoingFlow, sum_mul_headIndicator_eq_incomingFlow]
    rw [hcolumn] at hv
    linarith
  · intro hbal
    ext v
    -- Conversely, the nonroot balance equations rewrite each column evaluation to zero.
    have hcolumn :
        (u ᵥ* augmentedMtzMatrix root) v =
          flowAt Fin.DirectedPair.tail u v.1 - flowAt Fin.DirectedPair.head u v.1 := by
      calc
        (u ᵥ* augmentedMtzMatrix root) v
            = ∑ a : Fin.DirectedPair n,
                u a *
                  (((if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) -
                      (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0))) := by
                simp [Matrix.vecMul, dotProduct, augmentedMtzMatrix]
        _ = ∑ a : Fin.DirectedPair n,
              (u a * (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0) -
                u a * (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              ring
        _ = (∑ a : Fin.DirectedPair n, u a * (if Fin.DirectedPair.tail a = v.1 then (1 : ℝ) else 0)) -
              ∑ a : Fin.DirectedPair n, u a * (if Fin.DirectedPair.head a = v.1 then (1 : ℝ) else 0) := by
              rw [Finset.sum_sub_distrib]
        _ = flowAt Fin.DirectedPair.tail u v.1 - flowAt Fin.DirectedPair.head u v.1 := by
              rw [sum_mul_tailIndicator_eq_outgoingFlow, sum_mul_headIndicator_eq_incomingFlow]
    rw [hcolumn]
    calc
      flowAt Fin.DirectedPair.tail u v.1 - flowAt Fin.DirectedPair.head u v.1
          = flowAt Fin.DirectedPair.tail u v.1 - flowAt Fin.DirectedPair.tail u v.1 := by
              rw [hbal v]
      _ = 0 := by ring

/-- A nonnegative multiplier annihilating the augmented MTZ matrix is a
circulation on the complete loopless digraph. -/
theorem mem_circulationCone_of_vecMul_augmentedMtzMatrix_eq_zero
    {n : ℕ} {root : Fin n} {u : ArcCoords n}
    (hu_nonneg : 0 ≤ u) (hu_ann : u ᵥ* augmentedMtzMatrix root = 0) :
    u ∈ circulationCone Fin.DirectedPair.tail Fin.DirectedPair.head := by
  -- The annihilation equations give nonroot balance, and the root balance follows by total-flow
  -- conservation.
  rw [NetworkFlow.mem_circulationCone_iff, NetworkFlow.isCirculation_iff]
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hv : v = root
    · simpa only [hv] using
        balance_at_root_of_balance_off_root (root := root) Fin.DirectedPair.tail Fin.DirectedPair.head u
          ((vecMul_augmentedMtzMatrix_eq_zero_iff).1 hu_ann)
    · exact (vecMul_augmentedMtzMatrix_eq_zero_iff).1 hu_ann ⟨v, hv⟩
  · intro a
    exact hu_nonneg a

/-- If `root` lies on a simple circuit, exactly one circuit arc leaves
`root`. -/
private theorem simpleCircuit_outgoingRootArc_card_one
    {n : ℕ} {root : Fin n} {C : Finset (Fin.DirectedPair n)}
    (hC : IsSimpleCircuit Fin.DirectedPair.tail Fin.DirectedPair.head C)
    (hroot : root ∈ circuitVertexSet Fin.DirectedPair.tail Fin.DirectedPair.head C) :
    arcCountAt Fin.DirectedPair.tail C root = 1 := by
  -- This is the outgoing half of the one-in-one-out condition at `root`.
  exact (hC.one_in_one_out root hroot).2

/-- If `root` lies on a simple circuit, exactly one circuit arc enters
`root`. -/
private theorem simpleCircuit_incomingRootArc_card_one
    {n : ℕ} {root : Fin n} {C : Finset (Fin.DirectedPair n)}
    (hC : IsSimpleCircuit Fin.DirectedPair.tail Fin.DirectedPair.head C)
    (hroot : root ∈ circuitVertexSet Fin.DirectedPair.tail Fin.DirectedPair.head C) :
    arcCountAt Fin.DirectedPair.head C root = 1 := by
  -- This is the incoming half of the one-in-one-out condition at `root`.
  exact (hC.one_in_one_out root hroot).1

/-- A root-free simple circuit satisfies the augmented MTZ right-hand-side
inequality at every subtour-feasible point. -/
private theorem simpleCircuit_augmentedMtzRhs_nonneg_rootFree
    {n : ℕ} {root : Fin n} {x : ArcCoords n} {C : Finset (Fin.DirectedPair n)}
    (hx : x ∈ subtourPolyhedron n)
    (hC : IsSimpleCircuit Fin.DirectedPair.tail Fin.DirectedPair.head C)
    (hroot : root ∉ circuitVertexSet Fin.DirectedPair.tail Fin.DirectedPair.head C) :
    0 ≤ circuitCharacteristicVector C ⬝ᵥ augmentedMtzRhs root x := by
  classical
  let S : Finset (Fin n) := circuitVertices Fin.DirectedPair.tail Fin.DirectedPair.head C
  have hx_nonneg : ∀ a : Fin.DirectedPair n, 0 ≤ x a := (mem_subtourPolyhedron_iff.mp hx).1.2.2
  have hsubtour :=
    (mem_subtourPolyhedron_iff.mp hx).2
  have hS_nonempty : S.Nonempty := by
    -- A simple circuit has an arc, so its vertex set is nonempty.
    rcases hC.nonempty with ⟨a, ha⟩
    refine ⟨Fin.DirectedPair.tail a, ?_⟩
    exact (mem_circuitVertices_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.tail a)).2
        ((mem_circuitVertexSet_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.tail a)).2 ⟨a, ha, Or.inl rfl⟩)
  have hroot_not_mem_S : root ∉ S := by
    -- The root-free hypothesis transfers from the set-valued to the finset-valued vertex set.
    intro hmem
    exact hroot ((mem_circuitVertices_iff Fin.DirectedPair.tail Fin.DirectedPair.head C root).1 hmem)
  have hS_card_lt : S.card < n := by
    -- Missing the root forces the circuit vertex set to be a proper subset of `Fin n`.
    simpa [S] using Finset.card_lt_univ_of_notMem hroot_not_mem_S
  have hC_subset_internal : C ⊆ internalArcs S := by
    intro a ha
    -- Every circuit arc has both endpoints in the circuit vertex set.
    have htail_mem : Fin.DirectedPair.tail a ∈ S := by
      exact (mem_circuitVertices_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.tail a)).2
        ((mem_circuitVertexSet_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.tail a)).2 ⟨a, ha, Or.inl rfl⟩)
    have hhead_mem : Fin.DirectedPair.head a ∈ S := by
      exact (mem_circuitVertices_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.head a)).2
        ((mem_circuitVertexSet_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.head a)).2 ⟨a, ha, Or.inr rfl⟩)
    simp [internalArcs, S, htail_mem, hhead_mem]
  have hsum_le_internal :
      Finset.sum C x ≤ Finset.sum (internalArcs S) x := by
    -- Nonnegativity lets us enlarge the circuit sum to the whole internal-arc set of `S`.
    simpa using Finset.sum_le_sum_of_subset_of_nonneg hC_subset_internal
      (by
        intro a ha_internal ha_not_mem
        exact hx_nonneg a)
  have hsum_le_card :
      Finset.sum C x ≤ (S.card - 1 : ℝ) := by
    -- Apply the subtour inequality on the circuit vertex set.
    exact le_trans hsum_le_internal (hsubtour S hS_nonempty hS_card_lt)
  have hcard : C.card = S.card := by
    -- A simple circuit has as many arcs as incident vertices.
    simpa [S] using IsSimpleCircuit.card_eq_cardVertices hC
  have hroot_free_row :
      Finset.sum C (augmentedMtzRhs root x) =
        (C.card : ℝ) * (n - 1 : ℝ) - (n : ℝ) * Finset.sum C x := by
    -- On a root-free circuit, every row is a nonroot-to-nonroot MTZ row.
    calc
      Finset.sum C (augmentedMtzRhs root x)
          = Finset.sum C (fun a ↦ ((n - 1 : ℝ) - (n : ℝ) * x a)) := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              have htail_ne : Fin.DirectedPair.tail a ≠ root := by
                intro htail
                exact hroot ((mem_circuitVertexSet_iff Fin.DirectedPair.tail Fin.DirectedPair.head C root).2
                  ⟨a, ha, Or.inl htail⟩)
              have hhead_ne : Fin.DirectedPair.head a ≠ root := by
                intro hhead
                exact hroot ((mem_circuitVertexSet_iff Fin.DirectedPair.tail Fin.DirectedPair.head C root).2
                  ⟨a, ha, Or.inr hhead⟩)
              simp [augmentedMtzRhs, htail_ne, hhead_ne]
      _ = Finset.sum C (fun _a ↦ (n - 1 : ℝ)) - Finset.sum C (fun a ↦ (n : ℝ) * x a) := by
            rw [Finset.sum_sub_distrib]
      _ = (C.card : ℝ) * (n - 1 : ℝ) - (n : ℝ) * Finset.sum C x := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hcard_real : (C.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hcard
  have hS_card_le_n : (S.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_lt hS_card_lt
  -- Combine the subtour bound with the circuit cardinality identity.
  rw [circuitCharacteristicVector_dot_eq_sum, hroot_free_row]
  rw [hcard_real]
  have hscaled_sum :
      (n : ℝ) * Finset.sum C x ≤ (n : ℝ) * ((S.card - 1 : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hsum_le_card (by positivity)
  have hbaseline : 0 ≤ (n : ℝ) - (S.card : ℝ) := by
    linarith
  calc
    0 ≤ (n : ℝ) - (S.card : ℝ) := hbaseline
    _ = (S.card : ℝ) * (n - 1 : ℝ) - (n : ℝ) * ((S.card - 1 : ℝ)) := by
          ring
    _ ≤ (S.card : ℝ) * (n - 1 : ℝ) - (n : ℝ) * Finset.sum C x := by
          linarith

/-- A simple circuit through `root` also satisfies the augmented MTZ
right-hand-side inequality at every subtour-feasible point. -/
private theorem simpleCircuit_augmentedMtzRhs_nonneg_rootThrough
    {n : ℕ} {root : Fin n} {x : ArcCoords n} {C : Finset (Fin.DirectedPair n)}
    (hx : x ∈ subtourPolyhedron n)
    (hC : IsSimpleCircuit Fin.DirectedPair.tail Fin.DirectedPair.head C)
    (hroot : root ∈ circuitVertexSet Fin.DirectedPair.tail Fin.DirectedPair.head C) :
    0 ≤ circuitCharacteristicVector C ⬝ᵥ augmentedMtzRhs root x := by
  classical
  obtain ⟨outArc, hout_spec, hout_unique⟩ :=
    NetworkFlow.IsSimpleCircuit.existsUnique_outgoingArc hC root hroot
  obtain ⟨inArc, hin_spec, hin_unique⟩ :=
    NetworkFlow.IsSimpleCircuit.existsUnique_incomingArc hC root hroot
  let S : Finset (Fin n) := circuitVertices Fin.DirectedPair.tail Fin.DirectedPair.head C
  let T : Finset (Fin n) := S.erase root
  let R : Finset (Fin.DirectedPair n) := (C.erase outArc).erase inArc
  have hout_mem : outArc ∈ C := hout_spec.1
  have hout_tail : Fin.DirectedPair.tail outArc = root := hout_spec.2
  have hin_mem : inArc ∈ C := hin_spec.1
  have hin_head : Fin.DirectedPair.head inArc = root := hin_spec.2
  have hroot_mem_S : root ∈ S := by
    -- Transfer the root-incidence hypothesis from the set-valued to the finset-valued vertex set.
    exact (mem_circuitVertices_iff Fin.DirectedPair.tail Fin.DirectedPair.head C root).2 hroot
  have hout_head_ne : Fin.DirectedPair.head outArc ≠ root := Fin.DirectedPair.head_ne_of_tail_eq hout_tail
  have hin_tail_ne : Fin.DirectedPair.tail inArc ≠ root := Fin.DirectedPair.tail_ne_of_head_eq hin_head
  have hout_ne_in : outArc ≠ inArc := by
    -- The unique outgoing and incoming root arcs cannot coincide in a loopless digraph.
    intro hEq
    have hhead_out : Fin.DirectedPair.head outArc = root := by simpa [hEq] using hin_head
    exact hout_head_ne hhead_out
  have hin_mem_erase_out : inArc ∈ C.erase outArc := by
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ hout_ne_in hEq.symm, hin_mem⟩
  have hT_nonempty : T.Nonempty := by
    -- The head of the root-outgoing circuit arc is a nonroot vertex on the circuit.
    refine ⟨Fin.DirectedPair.head outArc, ?_⟩
    have hhead_mem_S : Fin.DirectedPair.head outArc ∈ S := by
      exact (mem_circuitVertices_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.head outArc)).2
        ((mem_circuitVertexSet_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.head outArc)).2
          ⟨outArc, hout_mem, Or.inr rfl⟩)
    exact Finset.mem_erase.mpr ⟨hout_head_ne, hhead_mem_S⟩
  have hT_card_lt : T.card < n := by
    -- Erasing `root` from the circuit vertex set makes it a proper subset of `Fin n`.
    have hroot_not_mem_T : root ∉ T := by
      simp [T]
    simpa using Finset.card_lt_univ_of_notMem (s := T) hroot_not_mem_T
  have hx_nonneg : ∀ a : Fin.DirectedPair n, 0 ≤ x a := (mem_subtourPolyhedron_iff.mp hx).1.2.2
  have hsubtour := (mem_subtourPolyhedron_iff.mp hx).2
  have hR_memC : ∀ a : Fin.DirectedPair n, a ∈ R → a ∈ C := by
    intro a haR
    have haR_out : a ∈ C.erase outArc := (Finset.mem_erase.mp haR).2
    exact (Finset.mem_erase.mp haR_out).2
  have hR_endpoints_nonroot :
      ∀ a : Fin.DirectedPair n, a ∈ R → Fin.DirectedPair.tail a ≠ root ∧ Fin.DirectedPair.head a ≠ root := by
    intro a haR
    have ha_ne_in : a ≠ inArc := (Finset.mem_erase.mp haR).1
    have haR_out : a ∈ C.erase outArc := (Finset.mem_erase.mp haR).2
    have ha_ne_out : a ≠ outArc := (Finset.mem_erase.mp haR_out).1
    have haC : a ∈ C := (Finset.mem_erase.mp haR_out).2
    constructor
    · -- Any remaining arc with tail `root` would be the unique outgoing root arc.
      intro htail
      exact ha_ne_out (hout_unique a ⟨haC, htail⟩)
    · -- Any remaining arc with head `root` would be the unique incoming root arc.
      intro hhead
      exact ha_ne_in (hin_unique a ⟨haC, hhead⟩)
  have hR_subset_internal : R ⊆ internalArcs T := by
    intro a haR
    have haC : a ∈ C := hR_memC a haR
    have htail_mem_S : Fin.DirectedPair.tail a ∈ S := by
      exact (mem_circuitVertices_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.tail a)).2
        ((mem_circuitVertexSet_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.tail a)).2 ⟨a, haC, Or.inl rfl⟩)
    have hhead_mem_S : Fin.DirectedPair.head a ∈ S := by
      exact (mem_circuitVertices_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.head a)).2
        ((mem_circuitVertexSet_iff Fin.DirectedPair.tail Fin.DirectedPair.head C (Fin.DirectedPair.head a)).2 ⟨a, haC, Or.inr rfl⟩)
    rcases hR_endpoints_nonroot a haR with ⟨htail_ne, hhead_ne⟩
    -- After removing the root, the remainder arcs are exactly internal to `T`.
    simp [internalArcs, T, htail_mem_S, hhead_mem_S, htail_ne, hhead_ne]
  have hsum_remainder_le_internal :
      Finset.sum R x ≤ Finset.sum (internalArcs T) x := by
    -- Nonnegativity lets us enlarge the remainder sum to all internal arcs of `T`.
    simpa using Finset.sum_le_sum_of_subset_of_nonneg hR_subset_internal
      (by
        intro a ha_internal ha_not_mem
        exact hx_nonneg a)
  have hsum_remainder_le_card :
      Finset.sum R x ≤ (T.card - 1 : ℝ) := by
    -- Apply the subtour inequality on the nonroot circuit vertices.
    exact le_trans hsum_remainder_le_internal (hsubtour T hT_nonempty hT_card_lt)
  have hC_card_succ : C.card = T.card + 1 := by
    -- A simple circuit has one more incident vertex before removing the root.
    have hcardS : C.card = S.card := by
      simpa [S] using IsSimpleCircuit.card_eq_cardVertices hC
    have hS_card : T.card + 1 = S.card := by
      simpa [T] using (Finset.card_erase_add_one hroot_mem_S)
    calc
      C.card = S.card := hcardS
      _ = T.card + 1 := hS_card.symm
  have hR_card_plus_two : R.card + 2 = C.card := by
    -- The remainder is obtained by erasing the unique outgoing and incoming root arcs.
    have hR_card : R.card + 1 = (C.erase outArc).card := by
      simpa [R] using (Finset.card_erase_add_one hin_mem_erase_out)
    have hErase_card : (C.erase outArc).card + 1 = C.card := by
      simpa using (Finset.card_erase_add_one hout_mem)
    calc
      R.card + 2 = (R.card + 1) + 1 := by simp [Nat.add_assoc]
      _ = (C.erase outArc).card + 1 := by rw [hR_card]
      _ = C.card := hErase_card
  have hR_card_succ : R.card + 1 = T.card := by
    have hsucc : Nat.succ (R.card + 1) = Nat.succ T.card := by
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hR_card_plus_two.trans hC_card_succ
    exact Nat.succ.inj hsucc
  have hsum_partition :
      Finset.sum C (augmentedMtzRhs root x) =
        augmentedMtzRhs root x outArc + augmentedMtzRhs root x inArc +
          Finset.sum R (augmentedMtzRhs root x) := by
    -- Split the circuit sum into the two root-incident arcs and the nonroot remainder.
    dsimp [R]
    rw [← Finset.add_sum_erase (s := C) (f := augmentedMtzRhs root x) hout_mem]
    rw [← Finset.add_sum_erase (s := C.erase outArc) (f := augmentedMtzRhs root x) hin_mem_erase_out]
    ring
  have hout_row : augmentedMtzRhs root x outArc = (-1 : ℝ) := by
    -- The outgoing root row is exactly the lower-bound row.
    simp [augmentedMtzRhs, hout_tail]
  have hin_row : augmentedMtzRhs root x inArc = (n - 1 : ℝ) := by
    -- The incoming root row is exactly the upper-bound row.
    simp [augmentedMtzRhs, hin_head, hin_tail_ne]
  have hsum_remainder_rows :
      Finset.sum R (augmentedMtzRhs root x) =
        (R.card : ℝ) * (n - 1 : ℝ) - (n : ℝ) * Finset.sum R x := by
    -- Every remaining arc is nonroot-to-nonroot, so each row is a standard MTZ arc row.
    calc
      Finset.sum R (augmentedMtzRhs root x)
          = Finset.sum R (fun a ↦ ((n - 1 : ℝ) - (n : ℝ) * x a)) := by
              refine Finset.sum_congr rfl ?_
              intro a haR
              rcases hR_endpoints_nonroot a haR with ⟨htail_ne, hhead_ne⟩
              simp [augmentedMtzRhs, htail_ne, hhead_ne]
      _ = Finset.sum R (fun _a ↦ (n - 1 : ℝ)) - Finset.sum R (fun a ↦ (n : ℝ) * x a) := by
            rw [Finset.sum_sub_distrib]
      _ = (R.card : ℝ) * (n - 1 : ℝ) - (n : ℝ) * Finset.sum R x := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hR_card_real : (R.card : ℝ) + 1 = (T.card : ℝ) := by
    exact_mod_cast hR_card_succ
  have htotal_rewrite :
      (-1 : ℝ) + (n - 1 : ℝ) + ((R.card : ℝ) * (n - 1 : ℝ) - (n : ℝ) * Finset.sum R x) =
        (T.card : ℝ) * (n - 1 : ℝ) - 1 - (n : ℝ) * Finset.sum R x := by
    have hR_card_eq : (R.card : ℝ) = (T.card : ℝ) - 1 := by
      linarith
    rw [hR_card_eq]
    ring
  have hn_nonneg : 0 ≤ (n : ℝ) := by
    exact_mod_cast Nat.zero_le n
  have hscaled_sum :
      (n : ℝ) * Finset.sum R x ≤ (n : ℝ) * ((T.card - 1 : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hsum_remainder_le_card hn_nonneg
  have hT_card_le_real : (T.card : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hT_card_lt
  have hbaseline : 0 ≤ (n : ℝ) - (T.card : ℝ) - 1 := by
    linarith
  -- Combine the root-arc decomposition with the subtour bound on the nonroot remainder.
  rw [circuitCharacteristicVector_dot_eq_sum, hsum_partition, hout_row, hin_row, hsum_remainder_rows]
  rw [htotal_rewrite]
  calc
    0 ≤ (n : ℝ) - (T.card : ℝ) - 1 := hbaseline
    _ = (T.card : ℝ) * (n - 1 : ℝ) - 1 - (n : ℝ) * ((T.card - 1 : ℝ)) := by
          ring
    _ ≤ (T.card : ℝ) * (n - 1 : ℝ) - 1 - (n : ℝ) * Finset.sum R x := by
          linarith

/-- Every simple circuit evaluates nonnegatively on the augmented MTZ
right-hand side of a subtour-feasible point. -/
private theorem simpleCircuit_augmentedMtzRhs_nonneg_of_memSubtour
    {n : ℕ} {root : Fin n} {x : ArcCoords n} {C : Finset (Fin.DirectedPair n)}
    (hx : x ∈ subtourPolyhedron n)
    (hC : IsSimpleCircuit Fin.DirectedPair.tail Fin.DirectedPair.head C) :
    0 ≤ circuitCharacteristicVector C ⬝ᵥ augmentedMtzRhs root x := by
  -- Split on whether the distinguished root lies on the circuit, then use the matching circuit
  -- estimate proved above.
  by_cases hroot : root ∈ circuitVertexSet Fin.DirectedPair.tail Fin.DirectedPair.head C
  · exact simpleCircuit_augmentedMtzRhs_nonneg_rootThrough hx hC hroot
  · exact simpleCircuit_augmentedMtzRhs_nonneg_rootFree hx hC hroot

/-- In the loopless complete digraph on `n` vertices, the subtour-elimination
polyhedron is contained in the projection onto the `x`-coordinates of the
Miller-Tucker-Zemlin polyhedron. -/
theorem subtourPolyhedron_subset_image_fst_mtzPolyhedron
    {n : ℕ}
    (root : Fin n) :
    subtourPolyhedron n ⊆ Prod.fst '' mtzPolyhedron root := by
  intro x hx
  rcases (mem_subtourPolyhedron_iff.mp hx) with ⟨hxdeg, _⟩
  rw [mem_image_fst_mtzPolyhedron_iff_existsNonrootPotential]
  refine ⟨hxdeg, ?_⟩
  rw [existsNonrootPotential_iff_augmentedMtzSystem]
  by_contra hno
  obtain ⟨u, hu⟩ :=
    (farkas_lemma_linear_inequalities (augmentedMtzMatrix root) (augmentedMtzRhs root x)).1 hno
  have hu_rhs_nonneg : 0 ≤ u ⬝ᵥ augmentedMtzRhs root x := by
    exact dot_nonneg_of_simpleCircuit_dot_nonneg
      (d := augmentedMtzRhs root x)
      (fun C hC ↦ simpleCircuit_augmentedMtzRhs_nonneg_of_memSubtour hx hC)
      u (mem_circulationCone_of_vecMul_augmentedMtzMatrix_eq_zero hu.nonneg hu.annihilates)
  exact (not_lt_of_ge hu_rhs_nonneg) hu.negative_rhs

end AsymmetricTravelingSalesmanProblem.MTZRelaxation
