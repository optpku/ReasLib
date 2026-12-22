/-
Project credit: https://github.com/TropicalFatFish/ReasBook-integer-programming
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import ReasLib.Analysis.Convex.IntegralCone
public import ReasLib.Analysis.Convex.RecessionCone.Set
public import ReasLib.LinearAlgebra.FinAppend
public import ReasLib.Optimization.MixedInteger

/-!
# Flattening mixed-integer coordinates

The equivalence `Fin.appendEquiv` concatenates the integer and continuous
coordinate blocks. It preserves convex hulls and transports recession cones,
while mixed integrality becomes integrality of the first block. If a
flattened set is a Minkowski sum of a base and a cone of nonnegative integer
combinations of integral rays, taking mixed-integer points restricts only
the base to first-block integral points.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 4.8.
-/

public section

open scoped BigOperators Pointwise

variable {n p : ℕ}

namespace MixedInteger

/-- A singleton-weighted finite sum collapses to its active coordinate. -/
private lemma sumCastIteMul_eq_active
    {k : ℕ}
    (f : Fin k → ℝ)
    (i : Fin k)
    (c : ℚ) :
    ∑ j : Fin k, (((if j = i then c else 0 : ℚ) : ℝ) * f j) = (c : ℝ) * f i := by
  -- Only the selected coordinate survives the singleton coefficient family.
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The selector row on the first flattened block evaluates to its selected coordinate. -/
private lemma sumFirstBlockSelectorRow_eq_active
    (u : Fin (n + p) → ℝ) (i : Fin n) (c : ℚ) :
    ∑ j : Fin (n + p),
        (((Fin.append
            (fun l : Fin n ↦ if l = i then c else 0)
            (fun _ : Fin p ↦ 0) j : ℚ) : ℝ) * u j) =
      (c : ℝ) * u (Fin.castAdd p i) := by
  -- Split the two coordinate blocks and collapse the unique nonzero term in the first block.
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  simpa using sumCastIteMul_eq_active (fun j : Fin n ↦ u (Fin.castAdd p j)) i c

end MixedInteger

/-- Flattening by `Fin.appendEquiv` rewrites mixed-integer membership as
membership in the flattened ambient set together with integrality of the first block. -/
lemma mem_flattened_mixed_integer_points_iff
    {P : Set (MixedRealPoint n p)}
    {u : Fin (n + p) → ℝ} :
    u ∈ (Fin.appendEquiv n p '' mixed_integer_points P) ↔
      u ∈ (Fin.appendEquiv n p '' P) ∧
        (fun i : Fin n ↦ u (Fin.castAdd p i)) ∈ integerVectors n := by
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    rcases (mem_mixed_integer_points_iff).1 hxy with ⟨hP, hxy_lattice⟩
    constructor
    · exact ⟨xy, hP, rfl⟩
    · rw [mem_mixed_integer_lattice_iff] at hxy_lattice
      simpa using hxy_lattice
  · rintro ⟨huP, hu_int⟩
    rcases huP with ⟨xy, hxyP, rfl⟩
    refine ⟨xy, ?_, rfl⟩
    refine (mem_mixed_integer_points_iff).2 ⟨hxyP, ?_⟩
    rw [mem_mixed_integer_lattice_iff]
    simpa using hu_int

/-- Flattening commutes with affine ray translations. -/
lemma Fin.appendEquiv_add_smul
    (x d : MixedRealPoint n p) (a : ℝ) :
    Fin.appendEquiv (α := ℝ) n p (x + a • d) =
      Fin.appendEquiv (α := ℝ) n p x + a • Fin.appendEquiv (α := ℝ) n p d := by
  calc
    Fin.appendEquiv (α := ℝ) n p (x + a • d)
        = Fin.appendEquiv (α := ℝ) n p x + Fin.appendEquiv (α := ℝ) n p (a • d) :=
          (Fin.isLinearMap_appendEquiv (n := n) (p := p)).map_add x (a • d)
    _ = Fin.appendEquiv (α := ℝ) n p x + a • Fin.appendEquiv (α := ℝ) n p d := by
          rw [(Fin.isLinearMap_appendEquiv (n := n) (p := p)).map_smul]

/-- Flattening commutes with convex hull because the flattening map is
linear. -/
lemma appendEquiv_image_convexHull
    (S : Set (MixedRealPoint n p)) :
    Fin.appendEquiv (α := ℝ) n p '' convexHull ℝ S =
      convexHull ℝ (Fin.appendEquiv (α := ℝ) n p '' S) := by
  simpa using (Fin.isLinearMap_appendEquiv (n := n) (p := p)).image_convexHull S

/-- Recession directions are preserved by the flattening equivalence. -/
lemma mem_recessionCone_flatten_iff
    {Q : Set (MixedRealPoint n p)}
    {d : MixedRealPoint n p} :
    Fin.appendEquiv n p d ∈ recessionCone ℝ (Fin.appendEquiv n p '' Q) ↔
      d ∈ recessionCone ℝ Q := by
  constructor
  · intro hd
    rw [mem_recessionCone_iff] at hd ⊢
    intro x hx a ha
    have hImage :
        Fin.appendEquiv n p x + a • Fin.appendEquiv n p d ∈
          Fin.appendEquiv n p '' Q := by
      exact hd ⟨x, hx, rfl⟩ a ha
    rcases hImage with ⟨y, hyQ, hyEq⟩
    have hyFlat : Fin.appendEquiv n p y = Fin.appendEquiv n p (x + a • d) := by
      calc
        Fin.appendEquiv n p y = Fin.appendEquiv n p x + a • Fin.appendEquiv n p d := hyEq
        _ = Fin.appendEquiv n p (x + a • d) := by
              symm
              exact Fin.appendEquiv_add_smul (n := n) (p := p) x d a
    have hy : y = x + a • d := (Fin.appendEquiv n p).injective hyFlat
    exact hy ▸ hyQ
  · intro hd
    rw [mem_recessionCone_iff] at hd ⊢
    rintro u ⟨x, hxQ, rfl⟩ a ha
    refine ⟨x + a • d, hd hxQ a ha, ?_⟩
    exact Fin.appendEquiv_add_smul (n := n) (p := p) x d a

/-- The flattened vectors whose first `n` coordinates are integers. -/
@[expose] def firstBlockIntegerSet (n p : ℕ) : Set (Fin (n + p) → ℝ) :=
  {u | (fun i : Fin n ↦ u (Fin.castAdd p i)) ∈ integerVectors n}

/-- Integral first blocks are closed under addition. -/
private lemma integerVectors_add
    {n : ℕ} {u v : Fin n → ℝ}
    (hu : u ∈ integerVectors n)
    (hv : v ∈ integerVectors n) :
    u + v ∈ integerVectors n := by
  rcases (mem_integerVectors_iff).1 hu with ⟨a, rfl⟩
  rcases (mem_integerVectors_iff).1 hv with ⟨b, rfl⟩
  refine (mem_integerVectors_iff).2 ⟨fun i ↦ a i + b i, ?_⟩
  funext i
  simp

/-- Integral first blocks are closed under subtraction. -/
private lemma integerVectors_sub
    {n : ℕ} {u v : Fin n → ℝ}
    (hu : u ∈ integerVectors n)
    (hv : v ∈ integerVectors n) :
    u - v ∈ integerVectors n := by
  rcases (mem_integerVectors_iff).1 hu with ⟨a, rfl⟩
  rcases (mem_integerVectors_iff).1 hv with ⟨b, rfl⟩
  refine (mem_integerVectors_iff).2 ⟨fun i ↦ a i - b i, ?_⟩
  funext i
  simp

/-- Every point in an integral ray cone has an integral first block. -/
private lemma firstBlock_mem_integerVectors_of_mem_integralIntcone
    {n p q : ℕ}
    {rays : Fin q → Fin (n + p) → ℤ}
    {u : Fin (n + p) → ℝ}
    (hu : u ∈ integral_intcone rays) :
    (fun i : Fin n ↦ u (Fin.castAdd p i)) ∈ integerVectors n := by
  rcases (mem_integral_intcone_iff).1 hu with ⟨a, rfl⟩
  refine (mem_integerVectors_iff).2
    ⟨fun i : Fin n ↦ ∑ j : Fin q, (a j : ℤ) * rays j (Fin.castAdd p i), ?_⟩
  funext i
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- If the flattened ambient set is the Minkowski sum of a base and an integral
cone, its flattened mixed-integer points are the sum of the integer slice of the base
and the same cone. -/
theorem flattenedMixedIntegerPoints_eq_baseSlice_add_integralIntcone
    {n p q : ℕ}
    {P : Set (MixedRealPoint n p)}
    {Q : Set (Fin (n + p) → ℝ)}
    {rays : Fin q → Fin (n + p) → ℤ}
    (hdecomp : Fin.appendEquiv n p '' P = Q + integral_intcone rays) :
    Fin.appendEquiv n p '' mixed_integer_points P =
      (Q ∩ firstBlockIntegerSet n p) + integral_intcone rays := by
  ext u
  constructor
  · intro hu
    rcases (mem_flattened_mixed_integer_points_iff (P := P) (u := u)).1 hu with
      ⟨huP, huInt⟩
    rw [hdecomp] at huP
    rcases Set.mem_add.1 huP with ⟨q, hqQ, c, hc, rfl⟩
    refine Set.mem_add.2 ⟨q, ?_, c, hc, rfl⟩
    refine ⟨hqQ, ?_⟩
    have hqcInt :
        (fun i : Fin n ↦ (q + c) (Fin.castAdd p i)) ∈ integerVectors n := by
      simpa [firstBlockIntegerSet] using huInt
    have hcInt :
        (fun i : Fin n ↦ c (Fin.castAdd p i)) ∈ integerVectors n :=
      firstBlock_mem_integerVectors_of_mem_integralIntcone hc
    have hqEq :
        (fun i : Fin n ↦ q (Fin.castAdd p i)) =
          (fun i : Fin n ↦ (q + c) (Fin.castAdd p i)) -
            fun i : Fin n ↦ c (Fin.castAdd p i) := by
      funext i
      simp [Pi.sub_apply]
    have hqInt :
        (fun i : Fin n ↦ q (Fin.castAdd p i)) ∈ integerVectors n := by
      rw [hqEq]
      exact integerVectors_sub hqcInt hcInt
    simpa [firstBlockIntegerSet] using hqInt
  · rintro ⟨q, hq, c, hc, rfl⟩
    rcases hq with ⟨hqQ, hqInt⟩
    refine (mem_flattened_mixed_integer_points_iff (P := P)).2 ⟨?_, ?_⟩
    · rw [hdecomp]
      exact Set.mem_add.2 ⟨q, hqQ, c, hc, rfl⟩
    · have hcInt :
          (fun i : Fin n ↦ c (Fin.castAdd p i)) ∈ integerVectors n :=
        firstBlock_mem_integerVectors_of_mem_integralIntcone hc
      have hqInt' :
          (fun i : Fin n ↦ q (Fin.castAdd p i)) ∈ integerVectors n := by
        simpa [firstBlockIntegerSet] using hqInt
      exact integerVectors_add hqInt' hcInt

/-- Concatenation with an empty second block is the first projection. -/
theorem Fin.appendEquiv_zero_eq_fst {α : Type*}
    (xy : (Fin n → α) × (Fin 0 → α)) :
    Fin.appendEquiv n 0 xy = xy.1 := by
  ext i
  simpa [Fin.appendEquiv] using Fin.append_left xy.1 xy.2 i

/-- Concatenating a vector with the zero vector on the empty coordinate block recovers the
original vector. -/
theorem Fin.appendEquiv_pair_zero (x : Fin n → ℝ) :
    Fin.appendEquiv n 0 (x, 0) = x :=
  Fin.appendEquiv_zero_eq_fst (x, 0)

namespace MixedInteger

/-- The lift of `P` to mixed space with no continuous coordinates consists of pairs whose
first coordinate block lies in `P`. -/
@[expose] def pureSet (P : Set (Fin n → ℝ)) : Set (MixedRealPoint n 0) :=
  {xy | xy.1 ∈ P}

/-- Flattening the lift with no continuous coordinates recovers the original set. -/
theorem image_appendEquiv_pureSet (P : Set (Fin n → ℝ)) :
    Fin.appendEquiv n 0 '' pureSet P = P := by
  ext x
  constructor
  · rintro ⟨xy, hxy, hEq⟩
    rw [Fin.appendEquiv_zero_eq_fst] at hEq
    exact hEq ▸ hxy
  · intro hx
    exact ⟨(x, 0), hx, Fin.appendEquiv_pair_zero x⟩

end MixedInteger
