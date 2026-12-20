/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import ReasLib.Analysis.Convex.StdSimplexFaces
public import ReasLib.Analysis.Convex.Polyhedral
import ReasLib.Analysis.Convex.SupportingHyperplane
import ReasLib.LinearAlgebra.AffineIndependent
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-! # Wheel Hamiltonian polytopes in rim and spoke coordinates -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace WheelHamiltonian

/-- The edge index set for the wheel `W_n`, with `Sum.inl i` representing the rim edge
`v_(i+1) v_(i+2)` and `Sum.inr i` representing the spoke `v_0 v_(i+1)`, both cyclically modulo
`n`. -/
abbrev Edge (n : ℕ) := Fin n ⊕ Fin n

/-- The edge-coordinate space of `W_n`, viewed as `ℝ^(2n)` with separate coordinates for rim and
spoke edges. -/
abbrev EdgeCoords (n : ℕ) := Edge n → ℝ

/-- The rim edge of `W_n` indexed by `i`. -/
def rimEdge {n : ℕ} (i : Fin n) : Edge n :=
  Sum.inl i

/-- The spoke edge of `W_n` indexed by `i`. -/
def spokeEdge {n : ℕ} (i : Fin n) : Edge n :=
  Sum.inr i

/-- The cyclic successor of an index on the rim of `W_n`. -/
def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (lt_of_lt_of_le (Nat.succ_pos _) (Nat.succ_le_of_lt i.is_lt))⟩

/-- The Hamiltonian-cycle incidence vector obtained by deleting the rim edge indexed by `missing`
and replacing it by the two spokes to its endpoints. -/
def cycleVector (n : ℕ) (missing : Fin n) : EdgeCoords n :=
  fun e ↦
    match e with
    | Sum.inl i => if i = missing then 0 else 1
    | Sum.inr i => if i = missing ∨ i = next missing then 1 else 0

/-- On rim coordinates, `cycleVector n missing` is `0` exactly at the deleted
rim edge and `1` on the remaining rim edges. -/
theorem cycleVector_apply_rim
    {n : ℕ} (missing i : Fin n) :
    cycleVector n missing (rimEdge i) =
      if i = missing then 0 else 1 := by
  simp [cycleVector, rimEdge]

/-- On spoke coordinates, `cycleVector n missing` is `1` exactly on the two
spokes incident to the deleted rim edge and `0` on all other spokes. -/
theorem cycleVector_apply_spoke
    {n : ℕ} (missing i : Fin n) :
    cycleVector n missing (spokeEdge i) =
      if i = missing ∨ i = next missing then 1 else 0 := by
  simp [cycleVector, spokeEdge]

/-- The set of Hamiltonian-cycle incidence vectors of the wheel `W_n`, indexed by the deleted rim
edge. -/
def cycleVectors (n : ℕ) : Set (EdgeCoords n) :=
  Set.range (cycleVector n)

/-- Membership in `cycleVectors n` means that the point is the incidence vector
of the Hamiltonian cycle obtained by deleting one rim edge of `W_n`. -/
theorem mem_cycleVectors_iff
    {n : ℕ} {x : EdgeCoords n} :
    x ∈ cycleVectors n ↔
      ∃ missing : Fin n, x = cycleVector n missing := by
  constructor
  · rintro ⟨missing, rfl⟩
    exact ⟨missing, rfl⟩
  · rintro ⟨missing, rfl⟩
    exact ⟨missing, rfl⟩

/-- Each deleted-rim-edge Hamiltonian cycle vector belongs to `cycleVectors n`.
-/
theorem cycleVector_mem_cycleVectors
    (n : ℕ) (missing : Fin n) :
    cycleVector n missing ∈ cycleVectors n :=
  Set.mem_range_self missing

/-- Distinct deleted rim edges of `W_n` yield distinct Hamiltonian-cycle incidence vectors. -/
theorem cycleVector_injective
    (n : ℕ) :
    Function.Injective (cycleVector n) := by
  intro missing₁ missing₂ h
  by_contra hne
  have hEval :
      cycleVector n missing₁ (rimEdge missing₁) =
        cycleVector n missing₂ (rimEdge missing₁) :=
    congrArg (fun x ↦ x (rimEdge missing₁)) h
  simp [cycleVector_apply_rim, hne] at hEval

/-- The deleted-rim-edge indexing family provides exactly `n` Hamiltonian-cycle incidence vectors.
-/
theorem cycleVectors_ncard
    (n : ℕ) :
    (cycleVectors n).ncard = n := by
  simpa [cycleVectors] using
    Set.ncard_range_of_injective (cycleVector_injective n)

/-- `Hamilton(W_n)`, defined as the convex hull of the `0,1` incidence vectors of the Hamiltonian
cycles of the wheel `W_n`. -/
def polytope (n : ℕ) : Set (EdgeCoords n) :=
  convexHull ℝ (cycleVectors n)

/-- `polytope n` unfolds to the convex hull of the Hamiltonian-cycle incidence
vectors of `W_n`. -/
theorem polytope_eq_convexHull
    (n : ℕ) :
    polytope n =
      convexHull ℝ (cycleVectors n) := rfl

/-- Each Hamiltonian-cycle incidence vector of `W_n` lies in `Hamilton(W_n)`. -/
theorem cycleVector_mem_polytope
    (n : ℕ) (missing : Fin n) :
    cycleVector n missing ∈ polytope n :=
  subset_convexHull ℝ (cycleVectors n)
    (cycleVector_mem_cycleVectors n missing)

/-- The cyclic successor on `Fin n` is injective when `n` is positive. -/
lemma next_injective
    {n : ℕ} (hn : 0 < n) :
    Function.Injective (next (n := n)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hrotate (i : Fin (q + 1)) : finRotate (q + 1) i = next i := by
    rw [finRotate_apply]
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod, next]
  intro i j hij
  apply (finRotate (q + 1)).injective
  simpa only [hrotate] using hij

/-- When `n ≥ 2`, the cyclic successor never fixes a rim index. -/
lemma next_ne_self
    {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    next i ≠ i := by
  intro hi
  -- Comparing values shows `(i + 1) % n = i`, impossible when `n ≥ 2`.
  have hval : (i.1 + 1) % n = i.1 := by
    simpa [next] using congrArg Fin.val hi
  have hi_lt : i.1 < n := i.is_lt
  by_cases hlt : i.1 + 1 < n
  · have hmod : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt hlt
    omega
  · have hge : n ≤ i.1 + 1 := le_of_not_gt hlt
    have hle : i.1 + 1 ≤ n := Nat.succ_le_of_lt hi_lt
    have hs : i.1 + 1 = n := le_antisymm hle hge
    have hmod : (i.1 + 1) % n = 0 := by
      have hpos : 0 < n := by omega
      simp [hs]
    rw [hmod] at hval
    omega

/-- The Hamiltonian-cycle incidence vectors lie in the ambient unit box.
-/
lemma cycleVectors_subset_unitBox
    (n : ℕ) :
    cycleVectors n ⊆
      Set.univ.pi (fun _ : Edge n ↦ Set.Icc (0 : ℝ) 1) := by
  intro x hx
  rcases mem_cycleVectors_iff.mp hx with ⟨missing, rfl⟩
  rw [Set.mem_univ_pi]
  intro e
  cases e with
  | inl i =>
      -- Rim coordinates are exactly `0` or `1`.
      by_cases h : i = missing
      · subst h
        simp [cycleVector]
      · simp [cycleVector, h]
  | inr i =>
      -- Spoke coordinates are exactly `0` or `1`.
      by_cases h : i = missing ∨ i = next missing
      · simp [cycleVector, h]
      · simp [cycleVector, h]

/-- The wheel Hamiltonian polytope stays inside the ambient unit box. -/
lemma polytope_subset_unitBox
    (n : ℕ) :
    polytope n ⊆
      Set.univ.pi (fun _ : Edge n ↦ Set.Icc (0 : ℝ) 1) := by
  -- Place the generators in the unit box and use convex-hull minimality.
  rw [polytope_eq_convexHull]
  refine convexHull_min (cycleVectors_subset_unitBox n) ?_
  exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1

/-- The extreme points of the ambient unit box are exactly the `0/1`
edge-coordinate vectors. -/
private lemma unitBox_extremePoints_eq_zeroOne
    (n : ℕ) :
    (Set.univ.pi (fun _ : Edge n ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ =
      {x : EdgeCoords n | ∀ e, x e = 0 ∨ x e = 1} := by
  -- Compute extreme points coordinatewise and simplify each interval to `{0, 1}`.
  rw [extremePoints_pi]
  ext x
  simp [Set.extremePoints_Icc, zero_le_one]

/-- The vertices of `Hamilton(W_n)`, expressed as real extreme points, are exactly the
Hamiltonian-cycle incidence vectors obtained by deleting one rim edge. -/
theorem extremePoints_polytope
    (n : ℕ) :
    (polytope n).extremePoints ℝ =
      cycleVectors n := by
  refine Set.Subset.antisymm ?_ ?_
  · -- Extreme points of a convex hull come from the generating set.
    exact extremePoints_convexHull_subset
  · intro x hx
    have hxHull : x ∈ polytope n :=
      subset_convexHull ℝ (cycleVectors n) hx
    have hxBoxExtreme :
        x ∈ (Set.univ.pi (fun _ : Edge n ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ := by
      rcases mem_cycleVectors_iff.mp hx with ⟨missing, rfl⟩
      rw [unitBox_extremePoints_eq_zeroOne]
      intro e
      cases e with
      | inl i =>
          -- Each rim coordinate is one of the two box vertices.
          by_cases h : i = missing
          · subst h
            simp [cycleVector]
          · simp [cycleVector, h]
      | inr i =>
          -- Each spoke coordinate is also one of the two box vertices.
          by_cases h : i = missing ∨ i = next missing
          · simp [cycleVector, h]
          · simp [cycleVector, h]
    -- Transfer extremality from the unit box to the smaller convex hull.
    exact
      inter_extremePoints_subset_extremePoints_of_subset
        (polytope_subset_unitBox n) ⟨hxHull, hxBoxExtreme⟩

/-- A point is a vertex of `Hamilton(W_n)` exactly when it is the incidence vector of the
Hamiltonian cycle obtained by deleting one rim edge. -/
theorem mem_extremePoints_polytope_iff
    {n : ℕ} {x : EdgeCoords n} :
    x ∈ (polytope n).extremePoints ℝ ↔
      ∃ missing : Fin n, x = cycleVector n missing := by
  rw [extremePoints_polytope]
  exact mem_cycleVectors_iff

/-- The equality face of `Hamilton(W_n)` cut out by the rim-edge upper bound
`x_(v_(i+1) v_(i+2)) ≤ 1`. -/
def rimUpperFace (n : ℕ) (i : Fin n) : Set (EdgeCoords n) :=
  {x | x ∈ polytope n ∧ x (rimEdge i) = 1}

/-- Membership in `rimUpperFace n i` means lying in `Hamilton(W_n)` and meeting the
rim-edge upper bound at equality. -/
theorem mem_rimUpperFace_iff
    {n : ℕ} (i : Fin n) {x : EdgeCoords n} :
    x ∈ rimUpperFace n i ↔
      x ∈ polytope n ∧ x (rimEdge i) = 1 := Iff.rfl

/-- The set of wheel edge-coordinate vectors satisfying the rim-edge sum equation, the spoke
reconstruction equalities, and the rim-edge upper bounds. -/
def constraintSet (n : ℕ) : Set (EdgeCoords n) :=
  {x |
    (∑ i : Fin n, x (rimEdge i)) = (n - 1 : ℝ) ∧
      (∀ i : Fin n,
        x (spokeEdge (next i)) =
          (2 : ℝ) - x (rimEdge i) - x (rimEdge (next i))) ∧
      (∀ i : Fin n, x (rimEdge i) ≤ 1)}

/-- Membership in `constraintSet n` means satisfying the rim-edge sum
equation, the spoke reconstruction equalities, and the rim-edge upper bounds. -/
theorem mem_constraintSet_iff
    {n : ℕ} {x : EdgeCoords n} :
    x ∈ constraintSet n ↔
      (∑ i : Fin n, x (rimEdge i)) = (n - 1 : ℝ) ∧
        (∀ i : Fin n,
          x (spokeEdge (next i)) =
            (2 : ℝ) - x (rimEdge i) - x (rimEdge (next i))) ∧
        (∀ i : Fin n, x (rimEdge i) ≤ 1) := Iff.rfl

/-- Relative to the deleted edge `0`, the nonzero rim coordinates of the
tail difference family are the negated standard basis vectors. -/
private lemma cycleVectorTailSub_apply_rim
    (n : ℕ) (j k : Fin n) :
    (cycleVector (n + 1) j.succ - cycleVector (n + 1) 0)
        (rimEdge k.succ) =
      if k = j then (-1 : ℝ) else 0 := by
  -- Evaluate both Hamiltonian-cycle vectors on the same nonzero rim coordinate.
  by_cases hkj : k = j
  · subst hkj
    norm_num [Pi.sub_apply, cycleVector_apply_rim]
  · norm_num [Pi.sub_apply, cycleVector_apply_rim, hkj]

/-- The spoke coordinate opposite `i` is recovered from the two adjacent
rim coordinates in the canonical constraint-set normal form. -/
lemma cycleVector_spoke_reconstruction
    (n : ℕ) (hn : 3 ≤ n) (missing i : Fin n) :
    cycleVector n missing (spokeEdge (next i)) =
      (2 : ℝ) - cycleVector n missing (rimEdge i) -
        cycleVector n missing (rimEdge (next i)) := by
  have hpos : 0 < n := by omega
  have htwo : 2 ≤ n := by omega
  have hnext_injective : Function.Injective (next (n := n)) :=
    next_injective hpos
  -- Split on whether the deleted rim edge is the left endpoint of the spoke under study.
  by_cases him : i = missing
  · subst missing
    have hnext_ne : next i ≠ i :=
      next_ne_self htwo i
    -- At the deleted rim edge, exactly the two incident spokes survive.
    norm_num [cycleVector_apply_spoke,
      cycleVector_apply_rim, hnext_ne]
  · -- Otherwise the spoke is present exactly when the deleted edge is the predecessor of `i`.
    by_cases hprev : next i = missing
    · norm_num [cycleVector_apply_spoke,
        cycleVector_apply_rim, him, hprev]
    · have hnext_ne : next i ≠ next missing := by
        intro hEq
        exact him (hnext_injective hEq)
      norm_num [cycleVector_apply_spoke,
        cycleVector_apply_rim, him, hprev, hnext_ne]

/-- Projecting the tail-difference family to the nonzero rim
coordinates identifies it with the negated standard basis, hence the tail family is linearly
independent. -/
private lemma cycleVectorTail_linearIndependent
    (n : ℕ) :
    LinearIndependent ℝ
      (fun j : Fin n ↦
        cycleVector (n + 1) j.succ -
          cycleVector (n + 1) 0) := by
  let projNonzeroRim : EdgeCoords (n + 1) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun k : Fin n => LinearMap.proj (rimEdge k.succ)
  have hproj :
      (projNonzeroRim ∘
        fun j : Fin n ↦
          cycleVector (n + 1) j.succ -
            cycleVector (n + 1) 0) =
        fun j : Fin n ↦ Pi.single j (-1 : ℝ) := by
    -- Evaluate the projection coordinatewise and use the tail rim formula.
    funext j
    ext k
    simpa [projNonzeroRim, LinearMap.proj_apply, Pi.single_apply] using
      cycleVectorTailSub_apply_rim n j k
  have himage :
      LinearIndependent ℝ
        (projNonzeroRim ∘
          fun j : Fin n ↦
            cycleVector (n + 1) j.succ -
              cycleVector (n + 1) 0) := by
    -- The projected family is the signed standard basis of `Fin n → ℝ`.
    rw [hproj]
    exact Pi.linearIndependent_single_of_ne_zero
      (v := fun _ : Fin n => (-1 : ℝ)) fun _ ↦ by norm_num
  -- Pull linear independence back along the projection map.
  exact LinearIndependent.of_comp projNonzeroRim himage

/-- Deleting one rim edge produces an affinely independent family of
wheel Hamiltonian-cycle incidence vectors. -/
lemma cycleVector_affineIndependent
    (n : ℕ) :
    AffineIndependent ℝ (cycleVector n) := by
  cases n with
  | zero =>
      -- The empty indexing family is automatically affinely independent.
      simpa using affineIndependent_of_subsingleton ℝ (cycleVector 0)
  | succ q =>
      -- Reduce affine independence to differences from the zeroth generator.
      rw [affineIndependent_iff_linearIndependent_tail_sub]
      exact cycleVectorTail_linearIndependent q

/-- The rim upper face is exactly the convex hull of the cycle vectors
whose deleted rim edge is not `i`. -/
lemma rimUpperFace_eq_convexHull
    (n : ℕ) (i : Fin n) :
    rimUpperFace n i =
      convexHull ℝ
        (Set.range (fun j : {j : Fin n // j ≠ i} ↦ cycleVector n j.1)) := by
  have hgenerators_le :
      cycleVectors n ⊆
        ((LinearMap.proj (rimEdge i) :
          EdgeCoords n →ₗ[ℝ] ℝ)) ⁻¹' Set.Iic (1 : ℝ) := by
    intro x hx
    rcases mem_cycleVectors_iff.mp hx with ⟨missing, rfl⟩
    -- Every Hamiltonian-cycle generator has rim coordinates in `{0, 1}`.
    by_cases hmi : i = missing
    · subst hmi
      simp [cycleVector_apply_rim]
    · simp [cycleVector_apply_rim, hmi]
  calc
    rimUpperFace n i
        = convexHull ℝ (cycleVectors n) ∩
            ((LinearMap.proj (rimEdge i) :
              EdgeCoords n →ₗ[ℝ] ℝ)) ⁻¹' ({1} : Set ℝ) := by
              -- Rewrite the face as the equality slice of the rim-coordinate projection.
              ext x
              simp [rimUpperFace, polytope_eq_convexHull]
    _ = convexHull ℝ
          (cycleVectors n ∩
            ((LinearMap.proj (rimEdge i) :
              EdgeCoords n →ₗ[ℝ] ℝ)) ⁻¹' ({1} : Set ℝ)) := by
              exact convexHull_inter_hyperplane_eq
                (cycleVectors n)
                (LinearMap.proj (rimEdge i) : EdgeCoords n →ₗ[ℝ] ℝ) 1
                hgenerators_le
    _ = convexHull ℝ
          (Set.range (fun j : {j : Fin n // j ≠ i} ↦ cycleVector n j.1)) := by
            -- The boundary generators are exactly the cycles omitting a different rim edge.
            congr 1
            ext x
            constructor
            · intro hx
              rcases hx with ⟨hxCycle, hxEq⟩
              rcases mem_cycleVectors_iff.mp hxCycle with ⟨missing, rfl⟩
              have hmissing_ne : missing ≠ i := by
                intro hmi
                subst hmi
                simp [cycleVector_apply_rim] at hxEq
              exact ⟨⟨missing, hmissing_ne⟩, rfl⟩
            · rintro ⟨j, rfl⟩
              refine ⟨cycleVector_mem_cycleVectors n j.1, ?_⟩
              have hji : i ≠ j.1 := by
                intro hij
                exact j.2 hij.symm
              simp [cycleVector_apply_rim, hji]

/-- The canonical barycentric weights from a feasible wheel point are
nonnegative and sum to `1`. -/
lemma constraintWeights_nonneg_sum_one
    {n : ℕ} {x : EdgeCoords n}
    (hn : 0 < n) (hx : x ∈ constraintSet n) :
    (∀ i : Fin n, 0 ≤ 1 - x (rimEdge i)) ∧
      (∑ i : Fin n, (1 - x (rimEdge i))) = 1 := by
  rw [mem_constraintSet_iff] at hx
  rcases hx with ⟨hxsum, _, hxbound⟩
  refine ⟨?_, ?_⟩
  · intro i
    -- The upper bound `x_e ≤ 1` gives nonnegative barycentric weights `1 - x_e`.
    linarith [hxbound i]
  · -- The rim-sum equation normalizes the barycentric weights.
    calc
      (∑ i : Fin n, (1 - x (rimEdge i)))
          = (∑ i : Fin n, (1 : ℝ)) - ∑ i : Fin n, x (rimEdge i) := by
              rw [Finset.sum_sub_distrib]
      _ = (n : ℝ) - (n - 1 : ℝ) := by simp [hxsum]
      _ = 1 := by
            have hpred : ((n - 1 : ℕ) : ℝ) + 1 = n := by
              exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_of_lt hn)
            linarith

/-- The barycentric weights `1 - x_e` reconstruct a feasible point of
the wheel constraint set as a weighted sum of the Hamiltonian-cycle generators. -/
lemma weightedCycleSum_eq_of_mem_constraintSet
    (n : ℕ) (hn : 3 ≤ n) {x : EdgeCoords n}
    (hx : x ∈ constraintSet n) :
    (∑ i : Fin n, (1 - x (rimEdge i)) • cycleVector n i) = x := by
  have hpos : 0 < n := by omega
  have htwo : 2 ≤ n := by omega
  have hweights := constraintWeights_nonneg_sum_one hpos hx
  rw [mem_constraintSet_iff] at hx
  rcases hx with ⟨_, hxspoke, _⟩
  have hnext_injective : Function.Injective (next (n := n)) :=
    next_injective hpos
  have hnext_surjective : Function.Surjective (next (n := n)) :=
    (Finite.injective_iff_surjective (f := next (n := n))).mp hnext_injective
  ext e
  cases e with
  | inl k =>
      -- On rim coordinates, all barycentric weights contribute except the deleted edge `k`.
      calc
        (∑ i : Fin n, (1 - x (rimEdge i)) • cycleVector n i)
            (rimEdge k)
            = ∑ i : Fin n,
                ((1 - x (rimEdge i)) • cycleVector n i)
                  (rimEdge k) := by
                    rw [Finset.sum_apply]
        _ = ∑ i : Fin n, (if k = i then 0 else 1 - x (rimEdge i)) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                rw [Pi.smul_apply, cycleVector_apply_rim]
                by_cases hik : k = i
                · simp [hik]
                · simp [hik]
        _ = Finset.sum (Finset.univ.erase k)
              (fun i : Fin n ↦ if k = i then 0 else 1 - x (rimEdge i)) := by
                symm
                exact
                  (Finset.sum_erase (s := Finset.univ)
                    (f := fun i : Fin n ↦ if k = i then 0 else 1 - x (rimEdge i))
                    (a := k) (by simp))
        _ = Finset.sum (Finset.univ.erase k) (fun i : Fin n ↦ 1 - x (rimEdge i)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hik : k ≠ i := by
                intro hki
                exact (Finset.mem_erase.mp hi).1 hki.symm
              simp [hik]
        _ = x (rimEdge k) := by
              have hsplit :
                  Finset.sum (Finset.univ.erase k) (fun i : Fin n ↦ 1 - x (rimEdge i)) +
                      (1 - x (rimEdge k)) =
                    ∑ i : Fin n, (1 - x (rimEdge i)) := by
                simpa using Finset.sum_erase_add
                  (f := fun i : Fin n ↦ 1 - x (rimEdge i))
                  (s := Finset.univ) (a := k) (Finset.mem_univ k)
              linarith [hsplit, hweights.2]
  | inr j =>
      rcases hnext_surjective j with ⟨i, rfl⟩
      have hnext_ne : i ≠ next i := by
        intro hi
        exact next_ne_self htwo i hi.symm
      -- On spoke coordinates, only the two adjacent deleted edges contribute.
      calc
        (∑ missing : Fin n,
            (1 - x (rimEdge missing)) • cycleVector n missing)
            (spokeEdge (next i))
            = ∑ missing : Fin n,
                ((1 - x (rimEdge missing)) • cycleVector n missing)
                  (spokeEdge (next i)) := by
                    rw [Finset.sum_apply]
        _ = ∑ missing : Fin n,
                (if next i = missing ∨ next i = next missing
                  then 1 - x (rimEdge missing) else 0) := by
                    refine Finset.sum_congr rfl ?_
                    intro missing hmissing
                    rw [Pi.smul_apply, cycleVector_apply_spoke]
                    by_cases h :
                        next i = missing ∨ next i = next missing
                    · simp [h]
                    · simp [h]
        _ = Finset.sum
                (Finset.univ.filter
                  (fun missing : Fin n ↦
                    next i = missing ∨ next i = next missing))
                (fun missing : Fin n ↦ 1 - x (rimEdge missing)) := by
                  rw [← Finset.sum_filter]
        _ = Finset.sum ({i, next i} : Finset (Fin n))
              (fun missing : Fin n ↦ 1 - x (rimEdge missing)) := by
                have hfilter :
                    Finset.univ.filter
                      (fun missing : Fin n ↦
                        next i = missing ∨ next i = next missing) =
                      ({i, next i} : Finset (Fin n)) := by
                  ext missing
                  simp [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                    hnext_injective.eq_iff, eq_comm, or_comm]
                rw [hfilter]
        _ = (2 : ℝ) - x (rimEdge i) - x (rimEdge (next i)) := by
              have hring :
                  (2 : ℝ) - (x (rimEdge i) + x (rimEdge (next i))) =
                    (2 : ℝ) - x (rimEdge i) - x (rimEdge (next i)) := by
                ring
              simpa [hnext_ne] using hring
        _ = x (spokeEdge (next i)) := by
              rw [hxspoke i]

/-- Every point of the wheel constraint set is a convex combination of
the Hamiltonian-cycle incidence vectors. -/
lemma constraintSet_subset_polytope
    (n : ℕ) (hn : 3 ≤ n) :
    constraintSet n ⊆ polytope n := by
  intro x hx
  have hpos : 0 < n := by omega
  have hweights := constraintWeights_nonneg_sum_one hpos hx
  rw [polytope_eq_convexHull]
  -- The feasible point is the barycenter of the Hamiltonian-cycle generators with the canonical
  -- rim-complement weights.
  exact mem_convexHull_of_exists_fintype
    (s := cycleVectors n)
    (x := x)
    (w := fun i : Fin n ↦ 1 - x (rimEdge i))
    (z := cycleVector n)
    hweights.1
    hweights.2
    (fun i ↦ cycleVector_mem_cycleVectors n i)
    (weightedCycleSum_eq_of_mem_constraintSet n hn hx)

/-- The wheel Hamiltonian constraint set is convex. -/
lemma convex_constraintSet
    (n : ℕ) :
    Convex ℝ (constraintSet n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_constraintSet_iff] at hx hy ⊢
  rcases hx with ⟨hxsum, hxspoke, hxbound⟩
  rcases hy with ⟨hysum, hyspoke, hybound⟩
  refine ⟨?_, ?_, ?_⟩
  · -- The rim-sum equation is preserved by affine combinations.
    calc
      ∑ i : Fin n, (a • x + b • y) (rimEdge i)
          = ∑ i : Fin n, (a * x (rimEdge i) + b * y (rimEdge i)) := by
              simp [Pi.smul_apply]
      _ = a * ∑ i : Fin n, x (rimEdge i) + b * ∑ i : Fin n, y (rimEdge i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = a * (n - 1 : ℝ) + b * (n - 1 : ℝ) := by rw [hxsum, hysum]
      _ = (n - 1 : ℝ) := by nlinarith
  · intro i
    -- Each spoke reconstruction equality is linear in the ambient coordinates.
    calc
      (a • x + b • y) (spokeEdge (next i))
          = a * x (spokeEdge (next i)) +
              b * y (spokeEdge (next i)) := by
                simp [Pi.smul_apply]
      _ = a * ((2 : ℝ) - x (rimEdge i) - x (rimEdge (next i))) +
            b * ((2 : ℝ) - y (rimEdge i) - y (rimEdge (next i))) := by
              rw [hxspoke, hyspoke]
      _ = (2 : ℝ) - (a * x (rimEdge i) + b * y (rimEdge i)) -
            (a * x (rimEdge (next i)) +
              b * y (rimEdge (next i))) := by
              nlinarith
      _ = (2 : ℝ) - (a • x + b • y) (rimEdge i) -
            (a • x + b • y) (rimEdge (next i)) := by
              simp [Pi.smul_apply]
  · intro i
    -- The rim upper bounds are preserved by convex combinations.
    have hxi : x (rimEdge i) ≤ 1 := hxbound i
    have hyi : y (rimEdge i) ≤ 1 := hybound i
    calc
      (a • x + b • y) (rimEdge i)
          = a * x (rimEdge i) + b * y (rimEdge i) := by
              simp [Pi.smul_apply]
      _ ≤ 1 := by nlinarith

/-- Each Hamiltonian-cycle incidence vector satisfies the wheel
constraint system when `n ≥ 3`. -/
lemma cycleVector_mem_constraintSet
    (n : ℕ) (hn : 3 ≤ n) (missing : Fin n) :
    cycleVector n missing ∈ constraintSet n := by
  rw [mem_constraintSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- The rim coordinates contribute `1` everywhere except at the deleted rim edge.
    calc
      ∑ i : Fin n, cycleVector n missing (rimEdge i)
          = ∑ i : Fin n, (if i = missing then (0 : ℝ) else 1) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [cycleVector_apply_rim]
      _ = Finset.sum (Finset.univ.erase missing)
            (fun i : Fin n ↦ if i = missing then (0 : ℝ) else 1) := by
            symm
            exact
              (Finset.sum_erase (s := Finset.univ)
                (f := fun i : Fin n ↦ if i = missing then (0 : ℝ) else 1)
                (a := missing) (by simp))
      _ = Finset.sum (Finset.univ.erase missing) (fun _ : Fin n ↦ (1 : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hi_ne : i ≠ missing := (Finset.mem_erase.mp hi).1
            simp [hi_ne]
      _ = ((Finset.univ.erase missing).card : ℝ) := by simp
      _ = (n - 1 : ℝ) := by
            have hnn : 1 ≤ n := by omega
            simp [Finset.card_erase_of_mem, Nat.cast_sub hnn]
  · intro i
    -- The spoke relation is exactly the local reconstruction lemma proved above.
    simpa using cycleVector_spoke_reconstruction n hn missing i
  · intro i
    -- Every rim coordinate is either `0` or `1`.
    by_cases hi : i = missing
    · subst hi
      simp [cycleVector_apply_rim]
    · simp [cycleVector_apply_rim, hi]

/-- The wheel Hamiltonian polytope satisfies every constraint because
its generators do and the constraint set is convex. -/
lemma polytope_subset_constraintSet
    (n : ℕ) (hn : 3 ≤ n) :
    polytope n ⊆ constraintSet n := by
  rw [polytope_eq_convexHull]
  refine convexHull_min ?_ (convex_constraintSet n)
  intro x hx
  rcases mem_cycleVectors_iff.mp hx with ⟨missing, rfl⟩
  -- Reduce the convex-hull generators to the already verified cycle-vector constraints.
  exact cycleVector_mem_constraintSet n hn missing

/-- For `n ≥ 3`, the affine dimension of `Hamilton(W_n)` is `n - 1`. -/
theorem polyhedronDim_polytope
    (n : ℕ) (hn : 3 ≤ n) :
    polyhedronDim (polytope n) = n - 1 := by
  have hcard : Fintype.card (Fin n) = (n - 1) + 1 := by
    rw [Fintype.card_fin]
    omega
  -- Rewrite the polyhedral dimension to the vector span of the generating vertex family.
  rw [polyhedronDim, polytope_eq_convexHull, affineSpan_convexHull,
    direction_affineSpan]
  exact (cycleVector_affineIndependent n).finrank_vectorSpan hcard

/-- The polytope `Hamilton(W_n)` has exactly `n` vertices, one for each deleted rim edge,
for every size `n` in the wheel coordinate model. -/
theorem ncard_extremePoints_polytope
    (n : ℕ) :
    ((polytope n).extremePoints ℝ).ncard = n := by
  rw [extremePoints_polytope]
  exact cycleVectors_ncard n

/-- The barycentric map sending simplex basis vertices to the wheel
Hamiltonian-cycle incidence vectors. -/
def barycentricMap (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] EdgeCoords n :=
  LinearMap.pi fun e : Edge n ↦
    ∑ i : Fin n, (cycleVector n i e) • LinearMap.proj i

/-- The barycentric map evaluates coordinatewise as the expected weighted
sum of Hamiltonian-cycle incidence vectors. -/
lemma barycentricMap_apply
    (n : ℕ) (z : Fin n → ℝ) (e : Edge n) :
    barycentricMap n z e =
      ∑ i : Fin n, z i * cycleVector n i e := by
  -- Evaluate the `pi`-linear map at one edge coordinate and simplify the projection summands.
  simp [barycentricMap, mul_comm]

/-- Each simplex basis vertex maps to the corresponding deleted-edge
Hamiltonian-cycle vector. -/
lemma barycentricMap_apply_single
    (n : ℕ) (i : Fin n) :
    barycentricMap n (Pi.single i (1 : ℝ)) =
      cycleVector n i := by
  -- The `i`-th basis vector selects exactly the `i`-th Hamiltonian-cycle generator.
  ext e
  simp [barycentricMap_apply, Pi.single_apply]

/-- On a rim coordinate, the barycentric image is the total weight minus
the weight of the omitted edge. -/
lemma barycentricMap_apply_rim
    (n : ℕ) (z : Fin n → ℝ) (k : Fin n) :
    barycentricMap n z (rimEdge k) =
      (∑ i : Fin n, z i) - z k := by
  -- Split off the deleted edge `k`; every other generator contributes `1` on rim coordinate `k`.
  calc
    barycentricMap n z (rimEdge k)
        = ∑ i : Fin n, z i * (if k = i then (0 : ℝ) else 1) := by
            simp [barycentricMap_apply,
              cycleVector_apply_rim]
    _ = Finset.sum (Finset.univ.erase k)
          (fun i : Fin n ↦ z i * (if k = i then (0 : ℝ) else 1)) := by
          symm
          exact
            (Finset.sum_erase (s := Finset.univ)
              (f := fun i : Fin n ↦ z i * (if k = i then (0 : ℝ) else 1))
              (a := k) (by simp))
    _ = Finset.sum (Finset.univ.erase k) (fun i : Fin n ↦ z i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hik : k ≠ i := by
            intro hki
            exact (Finset.mem_erase.mp hi).1 hki.symm
          simp [hik]
    _ = (∑ i : Fin n, z i) - z k := by
          exact
            (Finset.sum_erase_eq_sub (s := Finset.univ)
              (f := fun i : Fin n ↦ z i) (a := k) (Finset.mem_univ k))

/-- On the standard simplex, the `i`-th rim coordinate equals
`1 - z i`. -/
lemma barycentricMap_apply_rim_of_mem_stdSimplex
    {n : ℕ} {z : Fin n → ℝ} (hz : z ∈ standardSimplex ℝ (Fin n)) (i : Fin n) :
    barycentricMap n z (rimEdge i) = 1 - z i := by
  -- The simplex normalization turns the total barycentric weight into `1`.
  rw [barycentricMap_apply_rim]
  linarith [hz.2]

/-- The barycentric map is injective once at least two rim indices are
available. -/
lemma barycentricMap_injective
    (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (barycentricMap n) := by
  intro z w hzw
  let d : ℝ := (∑ i : Fin n, z i) - ∑ i : Fin n, w i
  have hcoord : ∀ k : Fin n, z k - w k = d := by
    intro k
    -- Equal barycentric images have equal rim coordinates, which isolates one coefficient gap.
    have hk :
        barycentricMap n z (rimEdge k) =
          barycentricMap n w (rimEdge k) := by
      exact congrArg (fun x : EdgeCoords n ↦ x (rimEdge k)) hzw
    rw [barycentricMap_apply_rim,
      barycentricMap_apply_rim] at hk
    dsimp [d]
    linarith
  have hsum_diff :
      ∑ k : Fin n, (z k - w k) = d := by
    -- Summing the coordinate gaps recovers the global weight difference.
    dsimp [d]
    rw [Finset.sum_sub_distrib]
  have hsum_const :
      ∑ k : Fin n, (z k - w k) = (n : ℝ) * d := by
    -- The rim identities show that every coordinate gap equals the same constant `d`.
    calc
      ∑ k : Fin n, (z k - w k) = ∑ k : Fin n, d := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          exact hcoord k
      _ = (n : ℝ) * d := by simp
  have hn_real : (1 : ℝ) < n := by
    exact_mod_cast lt_of_lt_of_le (show 1 < 2 by norm_num) hn
  have hd : d = 0 := by
    nlinarith [hsum_diff, hsum_const, hn_real]
  -- Once the common gap vanishes, every simplex coordinate agrees.
  ext k
  linarith [hcoord k, hd]

/-- The Hamiltonian-cycle generators are exactly the barycentric images
of the simplex basis vertices. -/
lemma cycleVectors_eq_image_basisRange
    (n : ℕ) :
    cycleVectors n =
      barycentricMap n ''
        Set.range (fun i : Fin n ↦ Pi.single i (1 : ℝ)) := by
  -- Match each deleted-edge generator with the corresponding simplex basis vector.
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Pi.single i (1 : ℝ), ⟨i, rfl⟩,
      barycentricMap_apply_single n i⟩
  · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (barycentricMap_apply_single n i).symm⟩

/-- The wheel Hamiltonian polytope is the barycentric image of the
standard simplex. -/
lemma polytope_eq_image_stdSimplex
    (n : ℕ) :
    polytope n =
      barycentricMap n '' standardSimplex ℝ (Fin n) := by
  -- Replace the simplex by the convex hull of its basis vertices and push that hull through the
  -- barycentric map.
  rw [polytope_eq_convexHull,
    cycleVectors_eq_image_basisRange]
  rw [← convexHull_range_single_eq_standardSimplex (R := ℝ) (ι := Fin n)]
  rw [← LinearMap.image_convexHull]

/-- The equality face `x_(rim i) = 1` is the barycentric image of the
simplex coordinate face `z i = 0`. -/
lemma rimUpperFace_eq_image_coordinateFace
    (n : ℕ) (i : Fin n) :
    rimUpperFace n i =
      barycentricMap n ''
        {z : Fin n → ℝ | z ∈ standardSimplex ℝ (Fin n) ∧ z i = 0} := by
  -- The rim coordinate is one precisely when its barycentric weight vanishes.
  ext x
  constructor
  · intro hx
    rw [mem_rimUpperFace_iff] at hx
    rcases hx with ⟨hxPoly, hxEq⟩
    rw [polytope_eq_image_stdSimplex] at hxPoly
    rcases hxPoly with ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    refine ⟨hz, ?_⟩
    have hcoord := barycentricMap_apply_rim_of_mem_stdSimplex
      (n := n) hz i
    linarith
  · rintro ⟨z, hz, rfl⟩
    rw [mem_rimUpperFace_iff]
    refine ⟨?_, ?_⟩
    · rw [polytope_eq_image_stdSimplex]
      exact ⟨z, hz.1, rfl⟩
    · have hcoord := barycentricMap_apply_rim_of_mem_stdSimplex
        (n := n) hz.1 i
      linarith [hcoord, hz.2]

/-- The injective barycentric map preserves affine-span dimension on
image sets. -/
private lemma finrank_direction_affineSpan_barycentricImage
    (n : ℕ) (hn : 2 ≤ n) {s : Set (Fin n → ℝ)} :
    Module.finrank ℝ
        (affineSpan ℝ (barycentricMap n '' s)).direction =
      Module.finrank ℝ (affineSpan ℝ s).direction := by
  let L := barycentricMap n
  let Laff : (Fin n → ℝ) →ᵃ[ℝ] EdgeCoords n := L.toAffineMap
  have hmap :
      affineSpan ℝ (L '' s) = AffineSubspace.map Laff (affineSpan ℝ s) := by
    -- Mapping the affine span is the canonical way to describe the image affine span.
    symm
    simpa [L, Laff] using (AffineSubspace.map_span Laff s)
  rw [hmap, AffineSubspace.map_direction]
  change Module.finrank ℝ (Submodule.map L (affineSpan ℝ s).direction) = _
  let e :
      (affineSpan ℝ s).direction ≃ₗ[ℝ]
        Submodule.map L (affineSpan ℝ s).direction :=
    Submodule.equivMapOfInjective L
      (barycentricMap_injective n hn)
      (affineSpan ℝ s).direction
  exact (LinearEquiv.finrank_eq e).symm

/-- Omitting one deleted-edge generator preserves affine independence. -/
private lemma omittedCycleVectors_affineIndependent
    (n : ℕ) (i : Fin n) :
    AffineIndependent ℝ
      (fun j : {j : Fin n // j ≠ i} ↦ cycleVector n j.1) := by
  -- This is the omitted-index subfamily of the already affine-independent cycle-vector family.
  exact (cycleVector_affineIndependent n).subtype {j : Fin n | j ≠ i}

/-- For `n ≥ 3`, each rim-edge upper bound `x_e ≤ 1` defines a facet of `Hamilton(W_n)`. -/
lemma isFacetOf_rimUpperFace
    (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    IsFacetOf (polytope n) (rimUpperFace n i) := by
  have htwo : 2 ≤ n := by omega
  have h_nonempty : (rimUpperFace n i).Nonempty := by
    -- Deleting the next rim edge keeps edge `i` present, so that generator lies on the face.
    refine ⟨cycleVector n (next i), ?_⟩
    rw [mem_rimUpperFace_iff]
    refine ⟨cycleVector_mem_polytope n (next i), ?_⟩
    have hineq : i ≠ next i := by
      intro hii
      exact (next_ne_self htwo i) hii.symm
    simp [cycleVector_apply_rim, hineq]
  have hvalid :
      ∀ x ∈ polytope n,
        (LinearMap.proj (rimEdge i) : EdgeCoords n →ₗ[ℝ] ℝ) x ≤ 1 := by
    intro x hx
    have hxBox := polytope_subset_unitBox n hx
    rw [Set.mem_univ_pi] at hxBox
    exact (hxBox (rimEdge i)).2
  have hx0_eq :
      (LinearMap.proj (rimEdge i) : EdgeCoords n →ₗ[ℝ] ℝ)
          (cycleVector n (next i)) = 1 := by
    have hineq : i ≠ next i := by
      intro hii
      exact (next_ne_self htwo i) hii.symm
    simp [LinearMap.proj_apply, cycleVector_apply_rim, hineq]
  have h_exposed : IsExposed ℝ (polytope n) (rimUpperFace n i) := by
    change IsExposed ℝ (polytope n)
      {x | x ∈ polytope n ∧ (LinearMap.proj (rimEdge i) : EdgeCoords n →ₗ[ℝ] ℝ) x = 1}
    rw [LinearMap.eq_set_eq_toExposed_of_mem (fun {_} hx ↦ hvalid _ hx)
      (cycleVector_mem_polytope n (next i)) hx0_eq]
    exact ContinuousLinearMap.toExposed.isExposed
  have h_face_dim :
      Module.finrank ℝ (affineSpan ℝ (rimUpperFace n i)).direction = n - 2 := by
    -- The face is the convex hull of an omitted affine-independent subfamily of size `n - 1`.
    rw [rimUpperFace_eq_convexHull, affineSpan_convexHull,
      direction_affineSpan]
    have hcard : Fintype.card {j : Fin n // j ≠ i} = (n - 2) + 1 := by
      rw [Fintype.card_subtype_compl]
      simp
      omega
    exact (omittedCycleVectors_affineIndependent n i).finrank_vectorSpan hcard
  have h_poly_dim :
      Module.finrank ℝ (affineSpan ℝ (polytope n)).direction = n - 1 := by
    simpa [polyhedronDim] using
      polyhedronDim_polytope n hn
  rw [isFacetOf_iff]
  -- The exposed omitted-generator face has codimension one inside the full wheel polytope.
  refine ⟨h_nonempty, h_exposed, ?_⟩
  rw [h_face_dim, h_poly_dim]
  omega

/-- Distinct rim indices define distinct upper-bound equality faces. -/
lemma rimUpperFace_injective
    (n : ℕ) :
    Function.Injective (rimUpperFace n) := by
  intro i j hij
  by_contra hne
  have hmem_j :
      cycleVector n i ∈ rimUpperFace n j := by
    rw [mem_rimUpperFace_iff]
    refine ⟨cycleVector_mem_polytope n i, ?_⟩
    have hji : j ≠ i := by simpa [eq_comm] using hne
    simp [cycleVector_apply_rim, hji]
  have hmem :
      cycleVector n i ∈ rimUpperFace n i := by
    simpa [hij] using hmem_j
  have hnot_mem :
      cycleVector n i ∉ rimUpperFace n i := by
    intro hi
    rw [mem_rimUpperFace_iff] at hi
    have : cycleVector n i (rimEdge i) = 1 := hi.2
    simp [cycleVector_apply_rim] at this
  exact hnot_mem hmem

/-- Every facet of the wheel Hamiltonian polytope is one of the rim-edge
upper-bound equality faces. -/
lemma facets_eq_range_rimUpperFace
    (n : ℕ) (hn : 3 ≤ n) :
    {F : Set (EdgeCoords n) | IsFacetOf (polytope n) F} =
      Set.range (rimUpperFace n) := by
  classical
  ext F
  constructor
  · intro hF
    have hpos : 0 < n := by omega
    have htwo : 2 ≤ n := by omega
    have hF' := isFacetOf_iff.mp hF
    obtain ⟨l, hF_eq⟩ := hF'.2.1 hF'.1
    let L := barycentricMap n
    let Fz : Set (Fin n → ℝ) :=
      {z | z ∈ standardSimplex ℝ (Fin n) ∧
        ∀ w ∈ standardSimplex ℝ (Fin n), l (L w) ≤ l (L z)}
    have hF_image : F = L '' Fz := by
      -- Pull the exposed wheel facet back along the barycentric simplex parametrization.
      ext x
      constructor
      · intro hx
        rw [hF_eq] at hx
        rw [polytope_eq_image_stdSimplex] at hx
        rcases hx.1 with ⟨z, hz, rfl⟩
        refine ⟨z, ?_, rfl⟩
        refine ⟨hz, ?_⟩
        intro w hw
        have hLw : L w ∈ L '' standardSimplex ℝ (Fin n) := ⟨w, hw, rfl⟩
        exact hx.2 (L w) hLw
      · rintro ⟨z, hz, rfl⟩
        rw [hF_eq]
        refine ⟨?_, ?_⟩
        · rw [polytope_eq_image_stdSimplex]
          exact ⟨z, hz.1, rfl⟩
        · intro y hy
          rw [polytope_eq_image_stdSimplex] at hy
          rcases hy with ⟨w, hw, rfl⟩
          exact hz.2 w hw
    have hFz_nonempty : Fz.Nonempty := by
      rcases hF'.1 with ⟨x, hx⟩
      rw [hF_image] at hx
      rcases hx with ⟨z, hz, rfl⟩
      exact ⟨z, hz⟩
    let Lclm : (Fin n → ℝ) →L[ℝ] EdgeCoords n := L.toContinuousLinearMap
    have hFz_exposed :
        IsExposed ℝ (standardSimplex ℝ (Fin n)) Fz := by
      -- The pulled-back maximizer set is exposed by the composed supporting functional.
      change IsExposed ℝ (standardSimplex ℝ (Fin n))
        ((l.comp Lclm).toExposed (standardSimplex ℝ (Fin n)))
      exact ContinuousLinearMap.toExposed.isExposed
    have hFz_dim :
        Module.finrank ℝ (affineSpan ℝ Fz).direction + 1 =
          Module.finrank ℝ (affineSpan ℝ (standardSimplex ℝ (Fin n))).direction := by
      -- Injectivity of the barycentric map transports the codimension-one equation to the simplex.
      have hdim := hF'.2.2
      rw [hF_image, polytope_eq_image_stdSimplex,
        finrank_direction_affineSpan_barycentricImage n htwo (s := Fz),
        finrank_direction_affineSpan_barycentricImage n htwo
          (s := standardSimplex ℝ (Fin n))] at hdim
      exact hdim
    have hFz_facet :
        IsFacetOf (standardSimplex ℝ (Fin n)) Fz := by
      exact ⟨hFz_nonempty, hFz_exposed, hFz_dim⟩
    rcases StdSimplex.facet_eq_coordinateFace (m := n) hpos hFz_facet with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    symm
    calc
      F = L '' Fz := hF_image
      _ = L '' {z : Fin n → ℝ | z ∈ standardSimplex ℝ (Fin n) ∧ z i = 0} := by rw [hi]
      _ = rimUpperFace n i := by
            simpa [L] using (rimUpperFace_eq_image_coordinateFace n i).symm
  · rintro ⟨i, rfl⟩
    exact isFacetOf_rimUpperFace n hn i

/-- For `n ≥ 3`, the wheel Hamiltonian polytope has exactly `n` facets. -/
theorem ncard_facets_polytope
    (n : ℕ) (hn : 3 ≤ n) :
    {F : Set (EdgeCoords n) | IsFacetOf (polytope n) F}.ncard = n := by
  classical
  -- Classify all facets as rim-coordinate faces and count those faces by injectivity.
  rw [facets_eq_range_rimUpperFace n hn]
  simpa using Set.ncard_range_of_injective (rimUpperFace_injective n)

/-- For `n ≥ 3`, the rim-edge sum equation, spoke reconstruction equalities, and rim-edge
upper bounds describe the wheel Hamiltonian polytope. -/
theorem polytope_eq_constraintSet
    (n : ℕ) (hn : 3 ≤ n) :
    polytope n = constraintSet n := by
  -- The forward inclusion is generatorwise convexity, and the reverse inclusion is the
  -- barycentric reconstruction proved above.
  refine Set.Subset.antisymm ?_ ?_
  · exact polytope_subset_constraintSet n hn
  · exact constraintSet_subset_polytope n hn

end WheelHamiltonian
