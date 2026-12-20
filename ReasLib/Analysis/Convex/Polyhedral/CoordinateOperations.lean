/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.CoordinateHalfspaces
public import ReasLib.Analysis.Convex.Homogenization.MixedHull
import Mathlib.LinearAlgebra.Matrix.Notation

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
-/

/-!
# Coordinate operations on polyhedra

Polyhedra in real coordinate space are closed under binary intersections
and under pullback along the map that prepends a coordinate equal to one.
Pulling back an inequality this way deletes its first coefficient and
subtracts that coefficient from the bound. The height-one lift of a
polyhedron is also polyhedral.

The module gives polyhedral presentations of the height-one hyperplane,
the origin singleton, the empty set, and the closed nonpositive orthant.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 19 and 21.
-/

public section

/-- Pulling back a dot-product sublevel along the height-one lift deletes the
first coefficient and subtracts it from the threshold. -/
theorem preimage_lift_one_dotSublevel
    {n : ℕ} (b : Fin (n + 1) → ℝ) (β : ℝ) :
    {x : Fin n → ℝ | (Fin.cases (1 : ℝ) x) ⬝ᵥ b ≤ β} =
      {x : Fin n → ℝ | x ⬝ᵥ (fun i => b (Fin.succ i)) ≤ β - b 0} := by
  ext x
  change Matrix.vecCons (1 : ℝ) x ⬝ᵥ b ≤ β ↔
    x ⬝ᵥ (fun i => b (Fin.succ i)) ≤ β - b 0
  rw [Matrix.cons_dotProduct, one_mul]
  change b 0 + x ⬝ᵥ (fun i => b (Fin.succ i)) ≤ β ↔
    x ⬝ᵥ (fun i => b (Fin.succ i)) ≤ β - b 0
  rw [le_sub_iff_add_le, add_comm (b 0)]

/-- The hyperplane of vectors with first coordinate one is polyhedral. -/
theorem isPolyhedralConvexSet_liftingHyperplane
    (n : ℕ) : IsPolyhedralConvexSet (n + 1) (liftingHyperplane n) := by
  rw [liftingHyperplane_eq]
  simpa [dotProduct_single_one] using
    (polyhedralConvexSet_solutionSet_linearEq_and_inequalities (n + 1) 1 0
      (fun _ => Pi.single (0 : Fin (n + 1)) (1 : ℝ)) (fun _ => 1)
      (fun _ => 0) (fun _ => 0))

/-- The intersection of two polyhedral convex sets is polyhedral. -/
theorem IsPolyhedralConvexSet.inter
    {n : ℕ} {C D : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvexSet n C) (hD : IsPolyhedralConvexSet n D) :
    IsPolyhedralConvexSet n (C ∩ D) := by
  obtain ⟨k, b, β, rfl⟩ := (isPolyhedralConvexSet_iff_exists_finite_halfspaces n C).1 hC
  obtain ⟨l, c, γ, rfl⟩ := (isPolyhedralConvexSet_iff_exists_finite_halfspaces n D).1 hD
  refine ⟨Sum (Fin k) (Fin l), inferInstance, Sum.elim b c, Sum.elim β γ, ?_⟩
  ext x
  simp [Set.mem_iInter, Sum.forall]

/-- The preimage of a polyhedral convex set under the height-one lift is polyhedral. -/
theorem IsPolyhedralConvexSet.preimage_lift_one
    {n : ℕ} {K : Set (Fin (n + 1) → ℝ)}
    (hK : IsPolyhedralConvexSet (n + 1) K) :
    IsPolyhedralConvexSet n {x : Fin n → ℝ | (Fin.cases (1 : ℝ) x) ∈ K} := by
  obtain ⟨k, b, β, rfl⟩ := (isPolyhedralConvexSet_iff_exists_finite_halfspaces _ K).1 hK
  refine (isPolyhedralConvexSet_iff_exists_finite_halfspaces n _).2
    ⟨k, fun i j => b i j.succ, fun i => β i - b i 0, ?_⟩
  calc
    {x : Fin n → ℝ | Fin.cases (1 : ℝ) x ∈ ⋂ i, {y | y ⬝ᵥ b i ≤ β i}} =
        ⋂ i, {x : Fin n → ℝ | Fin.cases (1 : ℝ) x ⬝ᵥ b i ≤ β i} := by
          ext x
          simp
    _ = _ := by
      simp only [preimage_lift_one_dotSublevel]

/-- The singleton containing the origin of real coordinate space is polyhedral. -/
theorem isPolyhedralConvexSet_singleton_zero {m : ℕ} :
    IsPolyhedralConvexSet m ({0} : Set (Fin m → ℝ)) := by
  have hzero : ({0} : Set (Fin m → ℝ)) =
      {x | (∀ i : Fin m, x ⬝ᵥ Pi.single i (1 : ℝ) = 0) ∧
          (∀ j : Fin 0, x ⬝ᵥ (0 : Fin m → ℝ) ≤ 0)} := by
    ext x
    simp [funext_iff]
  rw [hzero]
  exact polyhedralConvexSet_solutionSet_linearEq_and_inequalities m m 0
    (fun i => Pi.single i 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)

/-- The empty set in real coordinate space is polyhedral. -/
theorem isPolyhedralConvexSet_empty {n : ℕ} :
    IsPolyhedralConvexSet n (∅ : Set (Fin n → ℝ)) := by
  refine (isPolyhedralConvexSet_iff_exists_finite_halfspaces n _).2
    ⟨1, fun _ => 0, fun _ => -1, ?_⟩
  ext x
  simp

/-- The height-one slice over a polyhedral base set is polyhedral. Its first
coordinate is one and its remaining coordinates belong to the base set. -/
lemma IsPolyhedralConvexSet.height_one_slice
    {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC_polyhedral : IsPolyhedralConvexSet n C) :
    IsPolyhedralConvexSet (n + 1)
      {v : Fin (n + 1) → ℝ | v 0 = 1 ∧ (fun j : Fin n => v (Fin.succ j)) ∈ C} := by
  rcases (isPolyhedralConvexSet_iff_exists_finite_halfspaces n C).1 hC_polyhedral with
    ⟨k, b, β, hCeq⟩
  let aEq : Fin 1 → Fin (n + 1) → ℝ :=
    fun _ => Fin.cases (1 : ℝ) (fun _ : Fin n => 0)
  let αEq : Fin 1 → ℝ := fun _ => 1
  let bIneq : Fin k → Fin (n + 1) → ℝ := fun r => Fin.cases (0 : ℝ) (b r)
  let βIneq : Fin k → ℝ := β
  have hpoly_system :
      IsPolyhedralConvexSet (n + 1)
        {v : Fin (n + 1) → ℝ |
          (∀ t, v ⬝ᵥ aEq t = αEq t) ∧
            (∀ r, v ⬝ᵥ bIneq r ≤ βIneq r)} := by
    simpa [aEq, αEq, bIneq, βIneq] using
      (polyhedralConvexSet_solutionSet_linearEq_and_inequalities
        (n + 1) 1 k aEq αEq bIneq βIneq)
  have htarget_eq :
      {v : Fin (n + 1) → ℝ | v 0 = 1 ∧ (fun j : Fin n => v (Fin.succ j)) ∈ C} =
        {v : Fin (n + 1) → ℝ |
          (∀ t, v ⬝ᵥ aEq t = αEq t) ∧
            (∀ r, v ⬝ᵥ bIneq r ≤ βIneq r)} := by
    ext v
    simp [hCeq, aEq, αEq, bIneq, βIneq, dotProduct, Fin.sum_univ_succ]
  simpa [htarget_eq] using hpoly_system

open scoped BigOperators Matrix

/-- The closed nonpositive orthant in `ℝ^m` is nonempty and convex. -/
theorem nonempty_convex_nonpositiveOrthant (m : ℕ) :
    ({z : Fin m → ℝ | ∀ i : Fin m, z i ≤ 0} : Set (Fin m → ℝ)).Nonempty ∧
      Convex ℝ {z : Fin m → ℝ | ∀ i : Fin m, z i ≤ 0} := by
  constructor
  · exact ⟨fun _ => 0, by intro i; simp⟩
  · intro u hu v hv a b ha hb hab
    intro i
    have hu0 : u i ≤ 0 := hu i
    have hv0 : v i ≤ 0 := hv i
    have : a * u i + b * v i ≤ 0 := by
      nlinarith
    simpa [Pi.add_apply, smul_eq_mul] using this

/-- The closed nonpositive orthant is polyhedral. -/
theorem isPolyhedralConvexSet_nonpositiveOrthant (m : ℕ) :
    IsPolyhedralConvexSet m {z : Fin m → ℝ | ∀ i : Fin m, z i ≤ 0} := by
  let b : Fin m → Fin m → ℝ := fun i => Pi.single i (1 : ℝ)
  let β : Fin m → ℝ := fun _ => 0
  have hpoly :
      IsPolyhedralConvexSet m {z : Fin m → ℝ | ∀ i : Fin m, z ⬝ᵥ b i ≤ β i} := by
    simpa using
      (polyhedralConvexSet_solutionSet_linearEq_and_inequalities
        m 0 m (fun i : Fin 0 => (0 : Fin m → ℝ)) (fun i : Fin 0 => (0 : ℝ)) b β)
  have hEq :
      {z : Fin m → ℝ | ∀ i : Fin m, z ⬝ᵥ b i ≤ β i} =
        {z : Fin m → ℝ | ∀ i : Fin m, z i ≤ 0} := by
    ext z
    constructor
    · intro hz i
      have hzi : z ⬝ᵥ b i ≤ β i := hz i
      simpa [b, β] using hzi
    · intro hz i
      have hzi : z i ≤ 0 := hz i
      simpa [b, β] using hzi
  simpa [hEq] using hpoly
