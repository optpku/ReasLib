module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Optimization.IntegerProgramming.BinarySelector
public import ReasLib.Optimization.MixedPolyhedron.Recession
import ReasLib.Analysis.Convex.ProjectionCone.Rational
import ReasLib.Analysis.Convex.FinitelyGeneratedCone.Closed
import ReasLib.Analysis.Convex.PolyhedralProjection
import ReasLib.Set.FunctionLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Mixed-binary linear projections

A mixed-binary representation projects a rational linear system onto its
original integer and real coordinates, eliminating auxiliary real and
binary variables. Fixing the binary variables splits the projection into
finitely many slices. Eliminating the auxiliary real block gives rational
polyhedra with common left-hand-side matrices and assignment-dependent
right-hand sides. The module also gives a representation of the empty set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Chapter 4.
-/

public section

open scoped BigOperators Matrix MixedIntegerNotation
open ReasLib.Optimization.IntegerProgramming

/-- The projection onto the original mixed space `ℝ^n × ℝ^p` of the rational mixed-binary system
`Aint x_int + Areal x_real + B y + C z ≤ d`, where the original block `x_int` is integral and
the auxiliary integer vector `z` is binary. -/
@[expose] def mixed_binary_linear_projection
    {n p m q r : ℕ}
    (Aint : Matrix (Fin r) (Fin n) ℚ)
    (Areal : Matrix (Fin r) (Fin p) ℚ)
    (B : Matrix (Fin r) (Fin m) ℚ)
    (C : Matrix (Fin r) (Fin q) ℚ)
    (d : Fin r → ℚ) : Set (MixedRealPoint n p) :=
  {xy : MixedRealPoint n p |
    xy ∈ (ℤ^n×ℝ^p) ∧
      ∃ y : Fin m → ℝ,
        ∃ z : Fin q → ℤ,
          is_zero_one_vector (fun j ↦ (z j : ℝ)) ∧
            ∀ i : Fin r,
              (∑ j : Fin n, (Aint i j : ℝ) * xy.1 j) +
                  (∑ j : Fin p, (Areal i j : ℝ) * xy.2 j) +
                  (∑ j : Fin m, (B i j : ℝ) * y j) +
                  (∑ j : Fin q, (C i j : ℝ) * (z j : ℝ)) ≤
                (d i : ℝ)}

/-- Membership in `mixed_binary_linear_projection Aint Areal B C d` is exactly the existence of
auxiliary real variables `y` and binary auxiliary integer variables `z` satisfying the displayed
rational mixed-binary system, together with integrality of the original `x_int`-block. -/
theorem mem_mixed_binary_linear_projection_iff
    {n p m q r : ℕ}
    {Aint : Matrix (Fin r) (Fin n) ℚ}
    {Areal : Matrix (Fin r) (Fin p) ℚ}
    {B : Matrix (Fin r) (Fin m) ℚ}
    {C : Matrix (Fin r) (Fin q) ℚ}
    {d : Fin r → ℚ}
    {xy : MixedRealPoint n p} :
    xy ∈ mixed_binary_linear_projection Aint Areal B C d ↔
      xy ∈ (ℤ^n×ℝ^p) ∧
        ∃ y : Fin m → ℝ,
          ∃ z : Fin q → ℤ,
            is_zero_one_vector (fun j ↦ (z j : ℝ)) ∧
              ∀ i : Fin r,
                (∑ j : Fin n, (Aint i j : ℝ) * xy.1 j) +
                    (∑ j : Fin p, (Areal i j : ℝ) * xy.2 j) +
                    (∑ j : Fin m, (B i j : ℝ) * y j) +
                    (∑ j : Fin q, (C i j : ℝ) * (z j : ℝ)) ≤
                  (d i : ℝ) :=
  Iff.rfl

/-- A subset of `ℝ^n × ℝ^p` is mixed binary linear representable when it is the projection of a
rational mixed-binary linear system onto the original mixed-space variables. -/
@[expose] def is_mixed_binary_linear_representable
    {n p : ℕ} (S : Set (MixedRealPoint n p)) : Prop :=
  ∃ r m q : ℕ,
    ∃ Aint : Matrix (Fin r) (Fin n) ℚ,
      ∃ Areal : Matrix (Fin r) (Fin p) ℚ,
        ∃ B : Matrix (Fin r) (Fin m) ℚ,
          ∃ C : Matrix (Fin r) (Fin q) ℚ,
            ∃ d : Fin r → ℚ,
              S = mixed_binary_linear_projection Aint Areal B C d

/-- The slice for a fixed Boolean assignment `β` consists of the mixed-lattice
points with a real auxiliary witness satisfying the inequalities at the integer encoding of `β`. -/
@[expose] def mixed_binary_assignment_slice
    {n p m q r : ℕ}
    (Aint : Matrix (Fin r) (Fin n) ℚ)
    (Areal : Matrix (Fin r) (Fin p) ℚ)
    (B : Matrix (Fin r) (Fin m) ℚ)
    (C : Matrix (Fin r) (Fin q) ℚ)
    (d : Fin r → ℚ)
    (β : Fin q → Bool) : Set (MixedRealPoint n p) :=
  {xy : MixedRealPoint n p |
    xy ∈ (ℤ^n×ℝ^p) ∧
      ∃ y : Fin m → ℝ,
        ∀ i : Fin r,
          (∑ j : Fin n, (Aint i j : ℝ) * xy.1 j) +
              (∑ j : Fin p, (Areal i j : ℝ) * xy.2 j) +
              (∑ j : Fin m, (B i j : ℝ) * y j) +
              (∑ j : Fin q, (C i j : ℝ) * (((binary_assignment_to_int β) j : ℤ) : ℝ)) ≤
            (d i : ℝ)}

/-- Membership in a fixed-assignment slice is exactly the defining
mixed-lattice condition plus a real auxiliary witness for that assignment. -/
theorem mem_mixed_binary_assignment_slice_iff
    {n p m q r : ℕ}
    {Aint : Matrix (Fin r) (Fin n) ℚ}
    {Areal : Matrix (Fin r) (Fin p) ℚ}
    {B : Matrix (Fin r) (Fin m) ℚ}
    {C : Matrix (Fin r) (Fin q) ℚ}
    {d : Fin r → ℚ}
    {β : Fin q → Bool}
    {xy : MixedRealPoint n p} :
    xy ∈ mixed_binary_assignment_slice Aint Areal B C d β ↔
      xy ∈ (ℤ^n×ℝ^p) ∧
        ∃ y : Fin m → ℝ,
          ∀ i : Fin r,
            (∑ j : Fin n, (Aint i j : ℝ) * xy.1 j) +
                (∑ j : Fin p, (Areal i j : ℝ) * xy.2 j) +
                (∑ j : Fin m, (B i j : ℝ) * y j) +
                (∑ j : Fin q, (C i j : ℝ) * (((binary_assignment_to_int β) j : ℤ) : ℝ)) ≤
              (d i : ℝ) :=
  Iff.rfl

/-- A mixed-binary projection is the finite union of its fixed Boolean
assignment slices. -/
theorem mixed_binary_linear_projection_eq_iUnion_assignment_slices
    {n p m q r : ℕ}
    (Aint : Matrix (Fin r) (Fin n) ℚ)
    (Areal : Matrix (Fin r) (Fin p) ℚ)
    (B : Matrix (Fin r) (Fin m) ℚ)
    (C : Matrix (Fin r) (Fin q) ℚ)
    (d : Fin r → ℚ) :
    mixed_binary_linear_projection Aint Areal B C d =
      ⋃ β : Fin q → Bool, mixed_binary_assignment_slice Aint Areal B C d β := by
  ext xy
  constructor
  · intro hxy
    rw [mem_mixed_binary_linear_projection_iff] at hxy
    rcases hxy with ⟨hxy_int, y, z, hz_binary, hineq⟩
    -- Decode the integral `0/1` witness into an honest Boolean assignment.
    rcases exists_binary_assignment_eq_of_zero_one_integer_vector hz_binary with ⟨β, rfl⟩
    rw [Set.mem_iUnion]
    refine ⟨β, ?_⟩
    exact (mem_mixed_binary_assignment_slice_iff).2 ⟨hxy_int, y, hineq⟩
  · intro hxy
    rw [Set.mem_iUnion] at hxy
    rcases hxy with ⟨β, hβ⟩
    rw [mem_mixed_binary_linear_projection_iff]
    rcases (mem_mixed_binary_assignment_slice_iff).1 hβ with ⟨hxy_int, y, hineq⟩
    -- Re-encode the chosen Boolean assignment as the binary auxiliary integer vector.
    refine ⟨hxy_int, y, binary_assignment_to_int β,
      binary_assignment_to_int_is_zero_one_vector β, hineq⟩

/-- Multiplying the original mixed-system rows by the rational
multiplier matrix `Uᵀ` is exactly the same as asking the corresponding multiplier inequalities. -/
private lemma mem_multiplier_rationalMixedPolyhedron_iff
    {n p r t : ℕ}
    (Aint : Matrix (Fin r) (Fin n) ℚ)
    (Areal : Matrix (Fin r) (Fin p) ℚ)
    (U : Matrix (Fin r) (Fin t) ℚ)
    (rhs : Fin r → ℚ)
    {xy : MixedRealPoint n p} :
    xy ∈ rational_mixed_polyhedron (U.transpose * Aint) (U.transpose * Areal) (U.transpose *ᵥ rhs) ↔
      ∀ s : Fin t,
        (fun i ↦ (U i s : ℝ)) ⬝ᵥ
            ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) ≤
          (fun i ↦ (U i s : ℝ)) ⬝ᵥ (fun i ↦ (rhs i : ℝ)) := by
  -- Rewrite the multiplied left-hand side once so that each row becomes the corresponding
  -- dot-product multiplier inequality.
  rw [mem_rational_mixed_polyhedron_iff]
  have hInt :
      ((U.transpose * Aint).map (Rat.castHom ℝ)) *ᵥ xy.1 =
        fun s : Fin t ↦
          (fun i ↦ (U i s : ℝ)) ⬝ᵥ ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1) := by
    ext s
    calc
      (((U.transpose * Aint).map (Rat.castHom ℝ)) *ᵥ xy.1) s
          = (((U.transpose).map (Rat.castHom ℝ) * (Aint.map (Rat.castHom ℝ))) *ᵥ xy.1) s := by
              rw [Matrix.map_mul]
      _ = ((U.transpose).map (Rat.castHom ℝ) *ᵥ ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1)) s := by
            rw [← Matrix.mulVec_mulVec]
      _ = (fun i ↦ (U i s : ℝ)) ⬝ᵥ ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1) := by
            simp [Matrix.mulVec, dotProduct]
  have hReal :
      ((U.transpose * Areal).map (Rat.castHom ℝ)) *ᵥ xy.2 =
        fun s : Fin t ↦
          (fun i ↦ (U i s : ℝ)) ⬝ᵥ ((Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) := by
    ext s
    calc
      (((U.transpose * Areal).map (Rat.castHom ℝ)) *ᵥ xy.2) s
          = (((U.transpose).map (Rat.castHom ℝ) * (Areal.map (Rat.castHom ℝ))) *ᵥ xy.2) s := by
              rw [Matrix.map_mul]
      _ = ((U.transpose).map (Rat.castHom ℝ) *ᵥ ((Areal.map (Rat.castHom ℝ)) *ᵥ xy.2)) s := by
            rw [← Matrix.mulVec_mulVec]
      _ = (fun i ↦ (U i s : ℝ)) ⬝ᵥ ((Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) := by
            simp [Matrix.mulVec, dotProduct]
  have hRhs :
      (fun s : Fin t ↦ (((U.transpose *ᵥ rhs) s : ℚ) : ℝ)) =
        fun s : Fin t ↦
          (fun i ↦ (U i s : ℝ)) ⬝ᵥ (fun i ↦ (rhs i : ℝ)) := by
    ext s
    calc
      (((U.transpose *ᵥ rhs) s : ℚ) : ℝ)
          = ((U.transpose).map (Rat.castHom ℝ) *ᵥ (fun i ↦ (rhs i : ℝ))) s := by
              exact RingHom.map_mulVec (Rat.castHom ℝ) U.transpose rhs s
      _ = (fun i ↦ (U i s : ℝ)) ⬝ᵥ (fun i ↦ (rhs i : ℝ)) := by
            simp [Matrix.mulVec, dotProduct]
  -- After the rowwise normalization, the mixed-polyhedron membership is exactly the displayed
  -- family of multiplier inequalities.
  constructor
  · intro hxy
    intro s
    have hs := hxy s
    have hInt_s := congrFun hInt s
    have hReal_s := congrFun hReal s
    have hRhs_s := congrFun hRhs s
    calc
      (fun i ↦ (U i s : ℝ)) ⬝ᵥ
          ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2)
          = (((U.transpose * Aint).map (Rat.castHom ℝ)) *ᵥ xy.1) s +
              (((U.transpose * Areal).map (Rat.castHom ℝ)) *ᵥ xy.2) s := by
                rw [dotProduct_add, ← hInt_s, ← hReal_s]
      _ ≤ (fun i ↦ (U i s : ℝ)) ⬝ᵥ (fun i ↦ (rhs i : ℝ)) := by
            simpa [hRhs_s] using hs
  · intro hxy
    intro s
    have hs := hxy s
    have hInt_s := congrFun hInt s
    have hReal_s := congrFun hReal s
    have hRhs_s := congrFun hRhs s
    calc
      (((U.transpose * Aint).map (Rat.castHom ℝ)) *ᵥ xy.1) s +
          (((U.transpose * Areal).map (Rat.castHom ℝ)) *ᵥ xy.2) s
          = (fun i ↦ (U i s : ℝ)) ⬝ᵥ
              ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) := by
                rw [hInt_s, hReal_s, dotProduct_add]
      _ ≤ (fun i ↦ (U i s : ℝ)) ⬝ᵥ (fun i ↦ (rhs i : ℝ)) := hs
      _ = (fun i ↦ (((U.transpose *ᵥ rhs) i : ℚ) : ℝ)) s := by
            simpa [hRhs_s]

/-- Every fixed Boolean slice is the mixed-integer points of a rational
mixed polyhedron with one common left-hand-side matrix family. -/
theorem existsCommonAssignmentSlicePolyhedra
    {n p m q r : ℕ}
    (Aint : Matrix (Fin r) (Fin n) ℚ)
    (Areal : Matrix (Fin r) (Fin p) ℚ)
    (B : Matrix (Fin r) (Fin m) ℚ)
    (C : Matrix (Fin r) (Fin q) ℚ)
    (d : Fin r → ℚ) :
    ∃ t : ℕ,
      ∃ AprojInt : Matrix (Fin t) (Fin n) ℚ,
        ∃ AprojReal : Matrix (Fin t) (Fin p) ℚ,
          ∃ bproj : (Fin q → Bool) → Fin t → ℚ,
            ∀ β : Fin q → Bool,
              mixed_binary_assignment_slice Aint Areal B C d β =
                mixed_integer_points (rational_mixed_polyhedron AprojInt AprojReal (bproj β)) := by
  -- Choose one rational generator family for the projection cone of the auxiliary block `B`.
  rcases Matrix.exists_rational_projection_cone_generators B with ⟨t, U, hU⟩
  have hclosed : IsClosed (Conic.finitelyGeneratedCone (R := ℝ)
      (fun s : Fin t ↦ fun i : Fin r ↦ (U i s : ℝ))) := by
    change IsClosed ((PointedCone.hull ℝ
      (Set.range fun s : Fin t ↦ fun i : Fin r ↦ (U i s : ℝ))) : Set (Fin r → ℝ))
    rw [Matrix.coe_columnCone_eq_hull_range]
    exact Matrix.isClosed_columnCone (fun s : Fin t ↦ fun i : Fin r ↦ (U i s : ℝ))
  rw [hclosed.closure_eq] at hU
  let rhs : (Fin q → Bool) → Fin r → ℚ :=
    fun β i ↦ d i - ∑ j : Fin q, C i j * (((binary_assignment_to_int β) j : ℤ) : ℚ)
  refine ⟨t, U.transpose * Aint, U.transpose * Areal, fun β ↦ U.transpose *ᵥ rhs β, ?_⟩
  intro β
  ext xy
  have hproj :
      Prod.fst ''
          {xz : (Fin (n + p) → ℝ) × (Fin m → ℝ) |
            ((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ xz.1 +
                (B.map (Rat.castHom ℝ)) *ᵥ xz.2 ≤
              fun i : Fin r ↦ (rhs β i : ℝ)} =
        {x : Fin (n + p) → ℝ |
          ∀ s : Fin t,
            (fun i ↦ (U i s : ℝ)) ⬝ᵥ
                (((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ x) ≤
              (fun i ↦ (U i s : ℝ)) ⬝ᵥ (fun i : Fin r ↦ (rhs β i : ℝ))} := by
    -- This is exactly the projection theorem applied to the flattened mixed-space block.
    exact Matrix.fst_image_eq_generator_inequalities
      ((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ))
      (B.map (Rat.castHom ℝ))
      (fun i : Fin r ↦ (rhs β i : ℝ))
      (fun s : Fin t ↦ fun i : Fin r ↦ (U i s : ℝ))
      hU
  constructor
  · intro hxy
    rcases (mem_mixed_binary_assignment_slice_iff).1 hxy with ⟨hxy_int, y, hineq⟩
    have hflat_mem :
        Fin.append xy.1 xy.2 ∈
          Prod.fst ''
            {xz : (Fin (n + p) → ℝ) × (Fin m → ℝ) |
              ((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ xz.1 +
                  (B.map (Rat.castHom ℝ)) *ᵥ xz.2 ≤
                fun i : Fin r ↦ (rhs β i : ℝ)} := by
      rw [mem_image_fst_iff]
      refine ⟨y, ?_⟩
      intro i
      have hi := hineq i
      have hblock := congrFun (mixedConstraintMatrix_ratCast_mulVec_append Aint Areal xy.1 xy.2) i
      change
        (((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2 +
            (B.map (Rat.castHom ℝ)) *ᵥ y) i ≤
          (fun i : Fin r ↦ (rhs β i : ℝ)) i
      have hrhs :
          ((rhs β i : ℚ) : ℝ) =
            (d i : ℝ) -
              ∑ j : Fin q, (C i j : ℝ) * (((binary_assignment_to_int β) j : ℤ) : ℝ) := by
        simp [rhs]
      have hi' :
          ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) i +
              ((B.map (Rat.castHom ℝ)) *ᵥ y) i ≤
            (rhs β i : ℝ) := by
        rw [hrhs]
        change
          (∑ j : Fin n, (Aint i j : ℝ) * xy.1 j) +
              (∑ j : Fin p, (Areal i j : ℝ) * xy.2 j) +
              (∑ j : Fin m, (B i j : ℝ) * y j) ≤
            (d i : ℝ) -
              ∑ j : Fin q, (C i j : ℝ) * (((binary_assignment_to_int β) j : ℤ) : ℝ)
        linarith
      have hsumblock :
          ((((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2) i) +
              ((B.map (Rat.castHom ℝ)) *ᵥ y) i =
            ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) i +
              ((B.map (Rat.castHom ℝ)) *ᵥ y) i := by
        simpa using congrArg (fun t ↦ t + ((B.map (Rat.castHom ℝ)) *ᵥ y) i) hblock
      change
        ((((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2) i) +
            ((B.map (Rat.castHom ℝ)) *ᵥ y) i ≤
          (rhs β i : ℝ)
      rw [hsumblock]
      simpa [Pi.add_apply] using hi'
    have hmult :
        ∀ s : Fin t,
          (fun i ↦ (U i s : ℝ)) ⬝ᵥ
              (((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2) ≤
            (fun i ↦ (U i s : ℝ)) ⬝ᵥ (fun i : Fin r ↦ (rhs β i : ℝ)) := by
      have hproj_mem := congrArg (fun S : Set (Fin (n + p) → ℝ) ↦ Fin.append xy.1 xy.2 ∈ S) hproj
      simpa using hproj_mem.mp hflat_mem
    refine (mem_mixed_integer_points_iff).2 ?_
    refine ⟨?_, hxy_int⟩
    rw [mem_multiplier_rationalMixedPolyhedron_iff Aint Areal U (rhs β)]
    intro s
    have hblockDot :
        (fun i ↦ (U i s : ℝ)) ⬝ᵥ
            (((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2) =
          (fun i ↦ (U i s : ℝ)) ⬝ᵥ
            ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) := by
      simpa using
        congrArg (fun v ↦ (fun i ↦ (U i s : ℝ)) ⬝ᵥ v)
          (mixedConstraintMatrix_ratCast_mulVec_append Aint Areal xy.1 xy.2)
    have hs := hmult s
    rwa [hblockDot] at hs
  · intro hxy
    rcases (mem_mixed_integer_points_iff).1 hxy with ⟨hxy_poly, hxy_int⟩
    have hmultExpanded :
        ∀ s : Fin t,
          (fun i ↦ (U i s : ℝ)) ⬝ᵥ
              ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) ≤
            (fun i ↦ (U i s : ℝ)) ⬝ᵥ (fun i : Fin r ↦ (rhs β i : ℝ)) := by
      have hpoly' :=
        (mem_multiplier_rationalMixedPolyhedron_iff Aint Areal U (rhs β) (xy := xy)).1 hxy_poly
      intro s
      have hs := hpoly' s
      exact hs
    have hmult :
        ∀ s : Fin t,
          (fun i ↦ (U i s : ℝ)) ⬝ᵥ
              (((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2) ≤
            (fun i ↦ (U i s : ℝ)) ⬝ᵥ (fun i : Fin r ↦ (rhs β i : ℝ)) := by
      intro s
      have hblockDot :
          (fun i ↦ (U i s : ℝ)) ⬝ᵥ
              (((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2) =
            (fun i ↦ (U i s : ℝ)) ⬝ᵥ
              ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) := by
        simpa using
          congrArg (fun v ↦ (fun i ↦ (U i s : ℝ)) ⬝ᵥ v)
            (mixedConstraintMatrix_ratCast_mulVec_append Aint Areal xy.1 xy.2)
      have hs := hmultExpanded s
      rwa [← hblockDot] at hs
    have hflat_mem :
        Fin.append xy.1 xy.2 ∈
          Prod.fst ''
            {xz : (Fin (n + p) → ℝ) × (Fin m → ℝ) |
              ((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ xz.1 +
                  (B.map (Rat.castHom ℝ)) *ᵥ xz.2 ≤
                fun i : Fin r ↦ (rhs β i : ℝ)} := by
      have hproj_mem := congrArg (fun S : Set (Fin (n + p) → ℝ) ↦ Fin.append xy.1 xy.2 ∈ S) hproj
      exact hproj_mem.mpr hmult
    rw [mem_mixed_binary_assignment_slice_iff]
    refine ⟨hxy_int, ?_⟩
    rw [mem_image_fst_iff] at hflat_mem
    rcases hflat_mem with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    intro i
    have hyi := hy i
    have hblock := congrFun (mixedConstraintMatrix_ratCast_mulVec_append Aint Areal xy.1 xy.2) i
    change
      (((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2 +
          (B.map (Rat.castHom ℝ)) *ᵥ y) i ≤
        (fun i : Fin r ↦ (rhs β i : ℝ)) i at hyi
    have hyi' :
        ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) i +
            ((B.map (Rat.castHom ℝ)) *ᵥ y) i ≤
          (rhs β i : ℝ) := by
      have hsumblock :
          ((((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2) i) +
              ((B.map (Rat.castHom ℝ)) *ᵥ y) i =
            ((Aint.map (Rat.castHom ℝ)) *ᵥ xy.1 + (Areal.map (Rat.castHom ℝ)) *ᵥ xy.2) i +
              ((B.map (Rat.castHom ℝ)) *ᵥ y) i := by
        simpa using congrArg (fun t ↦ t + ((B.map (Rat.castHom ℝ)) *ᵥ y) i) hblock
      have hyi' := hyi
      change
        ((((mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2) i) +
            ((B.map (Rat.castHom ℝ)) *ᵥ y) i ≤
          (rhs β i : ℝ) at hyi'
      rw [hsumblock] at hyi'
      simpa [Pi.add_apply] using hyi'
    have hrhs :
        ((rhs β i : ℚ) : ℝ) =
          (d i : ℝ) -
            ∑ j : Fin q, (C i j : ℝ) * (((binary_assignment_to_int β) j : ℤ) : ℝ) := by
      simp [rhs]
    rw [hrhs] at hyi'
    change
      (∑ j : Fin n, (Aint i j : ℝ) * xy.1 j) +
          (∑ j : Fin p, (Areal i j : ℝ) * xy.2 j) +
          (∑ j : Fin m, (B i j : ℝ) * y j) ≤
        (d i : ℝ) -
          ∑ j : Fin q, (C i j : ℝ) * (((binary_assignment_to_int β) j : ℤ) : ℝ) at hyi'
    change
      (∑ j : Fin n, (Aint i j : ℝ) * xy.1 j) +
          (∑ j : Fin p, (Areal i j : ℝ) * xy.2 j) +
          (∑ j : Fin m, (B i j : ℝ) * y j) +
          ∑ j : Fin q, (C i j : ℝ) * (((binary_assignment_to_int β) j : ℤ) : ℝ) ≤
        (d i : ℝ)
    linarith

/-- The empty mixed set is mixed-binary linear representable via one
inconsistent rational inequality. -/
theorem empty_is_mixed_binary_linear_representable
    {n p : ℕ} :
    is_mixed_binary_linear_representable (∅ : Set (MixedRealPoint n p)) := by
  refine ⟨1, 0, 0,
    (0 : Matrix (Fin 1) (Fin n) ℚ),
    (0 : Matrix (Fin 1) (Fin p) ℚ),
    (0 : Matrix (Fin 1) (Fin 0) ℚ),
    (0 : Matrix (Fin 1) (Fin 0) ℚ),
    (fun _ : Fin 1 ↦ (-1 : ℚ)), ?_⟩
  ext xy
  constructor
  · intro hxy
    exact False.elim hxy
  · intro hxy
    rw [mem_mixed_binary_linear_projection_iff] at hxy
    rcases hxy with ⟨_, y, z, _, hineq⟩
    -- The unique inequality is `0 ≤ -1`, so the system is inconsistent.
    have hfalse : (0 : ℝ) ≤ (-1 : ℝ) := by
      simpa using hineq 0
    linarith
