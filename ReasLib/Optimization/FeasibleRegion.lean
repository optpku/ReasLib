/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Rat.Cast.CharZero
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.MixedInteger
public import ReasLib.Optimization.MixedInteger.Flattening
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Ring
import ReasLib.Optimization.Farkas
import ReasLib.Set.FunctionLaws

/-!
# Feasible regions for mixed-integer linear systems

A two-block system `A x + G y ≤ b` defines a mixed polyhedron. With
nonnegativity on both blocks, its mixed-integer feasible set is the intersection
of its LP relaxation with the lattice that requires integrality of `x`.
Concatenating the two coefficient blocks identifies mixed polyhedra with ordinary
polyhedra in the flattened coordinates, for real as well as rational data.

The file also characterizes containment of a nonempty mixed polyhedron by
nonnegative row multipliers and defines mixed-integer linear representability by
projection. A separate projection formula describes the elimination of a
nonnegative real block from an equality system by multiplier inequalities.
-/

open scoped IntegerVectorNotation Matrix MixedIntegerNotation

public section

section Definition12FeasibleRegion

variable {m n p : ℕ}

/-- The nonnegative mixed polyhedron `{(x, y) ∈ ℝ^n × ℝ^p | A x + G y ≤ b, x ≥ 0, y ≥ 0}` attached to real data `A`, `G`, and `b`. -/
def nonnegative_mixed_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) : Set (MixedRealPoint n p) :=
  {xy | A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧ 0 ≤ xy.1 ∧ 0 ≤ xy.2}

/-- Membership in `nonnegative_mixed_polyhedron A G b` is exactly the defining inequality system `A x + G y ≤ b` together with the nonnegativity constraints on both blocks. -/
theorem mem_nonnegative_mixed_polyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xy : MixedRealPoint n p} :
    xy ∈ nonnegative_mixed_polyhedron A G b ↔
      A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧ 0 ≤ xy.1 ∧ 0 ≤ xy.2 := by
  rfl

/-- The canonical LP-relaxation feasible region `{(x, y) ∈ ℝ_+^n × ℝ_+^p | A x + G y ≤ b}` attached to `A`, `G`, and `b`. -/
abbrev lp_relaxation_feasible_set
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) : Set (MixedRealPoint n p) :=
  nonnegative_mixed_polyhedron A G b

namespace lp_relaxation_feasible_set

/-- `lp_relaxation_feasible_set A G b` is definitionally the core owner `nonnegative_mixed_polyhedron A G b`. -/
theorem eq_nonnegative_mixed_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    lp_relaxation_feasible_set A G b = nonnegative_mixed_polyhedron A G b :=
  rfl

end lp_relaxation_feasible_set

/-- Membership in the LP-relaxation feasible region means satisfying `A x + G y ≤ b` together with the coordinatewise nonnegativity constraints `x ≥ 0` and `y ≥ 0`. -/
theorem mem_lp_relaxation_feasible_set_iff
    {A : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xy : MixedRealPoint n p} :
    xy ∈ lp_relaxation_feasible_set A G b ↔
      A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧ 0 ≤ xy.1 ∧ 0 ≤ xy.2 :=
  mem_nonnegative_mixed_polyhedron_iff

/-- The canonical mixed-integer feasible region `{(x, y) ∈ ℤ_+^n × ℝ_+^p | A x + G y ≤ b}` attached to `A`, `G`, and `b`. -/
abbrev milp_feasible_set
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) : Set (MixedRealPoint n p) :=
  lp_relaxation_feasible_set A G b ∩ mixed_integer_lattice n p

/-- Membership in the mixed-integer feasible region means satisfying the defining inequalities, coordinatewise nonnegativity, and membership in the canonical mixed lattice `ℤ^n × ℝ^p`. -/
theorem mem_milp_feasible_set_iff_mem_mixed_integer_lattice
    {A : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xy : MixedRealPoint n p} :
    xy ∈ milp_feasible_set A G b ↔
      A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧ 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ xy ∈ (ℤ^n×ℝ^p) := by
  rw [milp_feasible_set, Set.mem_inter_iff, mem_lp_relaxation_feasible_set_iff]
  constructor
  · rintro ⟨⟨hineq, hx_nonneg, hy_nonneg⟩, hxy_lattice⟩
    exact ⟨hineq, hx_nonneg, hy_nonneg, hxy_lattice⟩
  · rintro ⟨hineq, hx_nonneg, hy_nonneg, hxy_lattice⟩
    exact ⟨⟨hineq, hx_nonneg, hy_nonneg⟩, hxy_lattice⟩

/-- Membership in the mixed-integer feasible region means satisfying the defining inequalities, coordinatewise nonnegativity, and coordinatewise integrality of the `x`-block. -/
theorem mem_milp_feasible_set_iff
    {A : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xy : MixedRealPoint n p} :
    xy ∈ milp_feasible_set A G b ↔
      A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧ 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ ∀ j : Fin n, ∃ z : ℤ, xy.1 j = (z : ℝ) := by
  rw [mem_milp_feasible_set_iff_mem_mixed_integer_lattice]
  constructor
  · rintro ⟨hineq, hx_nonneg, hy_nonneg, hxy_lattice⟩
    refine ⟨hineq, hx_nonneg, hy_nonneg, ?_⟩
    have hx_integer : xy.1 ∈ ℤ^n := by
      exact mem_integerVectors_iff.mpr <| mem_mixed_integer_lattice_exists_iff.mp hxy_lattice
    rw [mem_integerVectors_iff_forall] at hx_integer
    simpa [Set.mem_range, eq_comm] using hx_integer
  · rintro ⟨hineq, hx_nonneg, hy_nonneg, hx_integral⟩
    refine ⟨hineq, hx_nonneg, hy_nonneg, ?_⟩
    have hx_integer : xy.1 ∈ ℤ^n := by
      rw [mem_integerVectors_iff_forall]
      simpa [Set.mem_range, eq_comm] using hx_integral
    exact mem_mixed_integer_lattice_exists_iff.mpr <| mem_integerVectors_iff.mp hx_integer

/-- The MILP feasible region is contained in its LP relaxation. -/
theorem milp_feasible_set_subset_lp_relaxation_feasible_set
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    milp_feasible_set A G b ⊆ lp_relaxation_feasible_set A G b := by
  intro xy hxy
  rw [milp_feasible_set, Set.mem_inter_iff] at hxy
  exact hxy.1

/-- Every point of the MILP feasible region lies in the canonical mixed lattice `ℤ^n × ℝ^p`. -/
theorem milp_feasible_set_subset_mixed_integer_lattice
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    milp_feasible_set A G b ⊆ (ℤ^n×ℝ^p) := by
  intro xy hxy
  exact (mem_milp_feasible_set_iff_mem_mixed_integer_lattice.mp hxy).2.2.2

/-- The mixed-integer feasible region obtained from rational matrices and right-hand side data by
casting all coefficients into `ℝ`. -/
abbrev rationalMixedIntegerLinearSet
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) : Set (MixedRealPoint n p) :=
  milp_feasible_set (A.map (Rat.castHom ℝ)) (G.map (Rat.castHom ℝ)) fun i ↦ (b i : ℝ)

/-- Membership in the rational mixed-integer feasible region is characterized by the cast linear
system, nonnegativity of both coordinate blocks, and integrality of the first block. -/
theorem mem_rationalMixedIntegerLinearSet_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    {xy : MixedRealPoint n p} :
    xy ∈ rationalMixedIntegerLinearSet A G b ↔
      ((A.map (Rat.castHom ℝ)) *ᵥ xy.1 + (G.map (Rat.castHom ℝ)) *ᵥ xy.2 ≤ fun i ↦ (b i : ℝ)) ∧
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ ∀ j : Fin n, ∃ z : ℤ, xy.1 j = (z : ℝ) :=
  mem_milp_feasible_set_iff
    (A := A.map (Rat.castHom ℝ))
    (G := G.map (Rat.castHom ℝ))
    (b := fun i ↦ (b i : ℝ))
    (xy := xy)

end Definition12FeasibleRegion

section MixedPolyhedron

/-- The block matrix `[A G]` obtained by concatenating the columns of `A` and `G`. -/
@[expose] def mixedConstraintMatrix
    {m n p : ℕ} {α : Type*}
    (A : Matrix (Fin m) (Fin n) α)
    (G : Matrix (Fin m) (Fin p) α) :
    Matrix (Fin m) (Fin (n + p)) α :=
  fun i ↦ Fin.addCases (A i) (G i)

/-- The first block of a row vector times a column concatenation is its product with `A`. -/
theorem vecMul_mixedConstraintMatrix_castAdd
    {m n p : ℕ} {α : Type*} [NonUnitalNonAssocSemiring α]
    (A : Matrix (Fin m) (Fin n) α) (G : Matrix (Fin m) (Fin p) α)
    (u : Fin m → α) (j : Fin n) :
    (u ᵥ* mixedConstraintMatrix A G) (Fin.castAdd p j) = (u ᵥ* A) j := by
  simp [Matrix.vecMul, dotProduct, mixedConstraintMatrix]

/-- The second block of a row vector times a column concatenation is its product with `G`. -/
theorem vecMul_mixedConstraintMatrix_natAdd
    {m n p : ℕ} {α : Type*} [NonUnitalNonAssocSemiring α]
    (A : Matrix (Fin m) (Fin n) α) (G : Matrix (Fin m) (Fin p) α)
    (u : Fin m → α) (j : Fin p) :
    (u ᵥ* mixedConstraintMatrix A G) (Fin.natAdd n j) = (u ᵥ* G) j := by
  simp [Matrix.vecMul, dotProduct, mixedConstraintMatrix]

/-- Entrywise maps commute with the concatenation of two matrix blocks. -/
theorem mixedConstraintMatrix_map
    {m n p : ℕ} {α β : Type*}
    (A : Matrix (Fin m) (Fin n) α) (G : Matrix (Fin m) (Fin p) α) (f : α → β) :
    (mixedConstraintMatrix A G).map f = mixedConstraintMatrix (A.map f) (G.map f) := by
  ext i j
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp [mixedConstraintMatrix]
  · intro k
    simp [mixedConstraintMatrix]

/-- Multiplying `mixedConstraintMatrix A G` against `Fin.append x y` recovers the mixed left-hand
side `A *ᵥ x + G *ᵥ y`. -/
theorem mixedConstraintMatrix_mulVec_append
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (x : Fin n → ℝ)
    (y : Fin p → ℝ) :
    mixedConstraintMatrix A G *ᵥ Fin.append x y = A *ᵥ x + G *ᵥ y := by
  -- Split the block matrix-vector product along the appended coordinates.
  ext i
  simp [mixedConstraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- The mixed polyhedron cut out by the real block system `A *ᵥ x + G *ᵥ y ≤ b`, pulled back from
the feasible region on `Fin (n + p) → ℝ` along `Fin.appendEquiv`. -/
@[expose] def real_mixed_polyhedron
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    Set (MixedRealPoint n p) :=
  (Fin.appendEquiv n p).symm '' primal_feasible_region (mixedConstraintMatrix A G) b

/-- Membership in `real_mixed_polyhedron A G b` is exactly the inequality system
`A *ᵥ x + G *ᵥ y ≤ b`. -/
theorem mem_real_mixed_polyhedron_iff
    {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ}
    {b : Fin m → ℝ}
    {xy : MixedRealPoint n p} :
    xy ∈ real_mixed_polyhedron A G b ↔ A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b := by
  rw [real_mixed_polyhedron, Set.mem_image_equiv, Equiv.symm_symm,
    mem_primal_feasible_region_iff]
  change mixedConstraintMatrix A G *ᵥ Fin.append xy.1 xy.2 ≤ b ↔
    A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b
  rw [mixedConstraintMatrix_mulVec_append]

/-- The mixed polyhedron cut out by rational matrices `A`, `G` and a real right-hand side `b`. -/
@[expose] def rationalMatrixMixedPolyhedron
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℝ) :
    Set (MixedRealPoint n p) :=
  real_mixed_polyhedron (A.map (Rat.castHom ℝ)) (G.map (Rat.castHom ℝ)) b

/-- Membership in the region with rational matrices and a real right-hand side is
the original mixed block inequality after coercing both matrices to real entries. -/
theorem mem_rationalMatrixMixedPolyhedron_iff
    {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℝ} {xy : MixedRealPoint n p} :
    xy ∈ rationalMatrixMixedPolyhedron A G b ↔
      (A.map (Rat.castHom ℝ)) *ᵥ xy.1 + (G.map (Rat.castHom ℝ)) *ᵥ xy.2 ≤ b :=
  mem_real_mixed_polyhedron_iff

/-- The mixed-integer set represented by the explicit real system `A *ᵥ x + G *ᵥ y ≤ b`, with the
first block constrained to lie in `mixed_integer_lattice n p`. -/
@[expose]
def realMixedIntegerLinearSet
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    Set (MixedRealPoint n p) :=
  real_mixed_polyhedron A G b ∩ mixed_integer_lattice n p

/-- Membership in `realMixedIntegerLinearSet A G b` is exactly the defining mixed system together
with integrality of the first block. -/
theorem mem_realMixedIntegerLinearSet_iff
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (xy : MixedRealPoint n p) :
    xy ∈ realMixedIntegerLinearSet A G b ↔
      A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧ xy ∈ mixed_integer_lattice n p := by
  -- Normalize membership in the defining intersection to the two intended constraints.
  rw [realMixedIntegerLinearSet, Set.mem_inter_iff, mem_real_mixed_polyhedron_iff]

/-- A subset of the mixed space is a mixed polyhedron when its flattening along `Fin.appendEquiv`
is a polyhedron given by finitely many linear inequalities. -/
@[expose] def is_mixed_polyhedron
    {n p : ℕ}
    (P : Set (MixedRealPoint n p)) : Prop :=
  is_polyhedron ((Fin.appendEquiv n p) '' P)

/-- A mixed-coordinate set is a mixed polyhedron exactly when its flattened image is a polyhedron. -/
theorem is_mixed_polyhedron_iff
    {n p : ℕ}
    {P : Set (MixedRealPoint n p)} :
    is_mixed_polyhedron P ↔ is_polyhedron ((Fin.appendEquiv n p) '' P) := by
  rfl

/-- Flattening `real_mixed_polyhedron A G b` along `Fin.appendEquiv` recovers the flat polyhedron
cut out by `mixedConstraintMatrix A G`. -/
theorem image_real_mixed_polyhedron_eq_polyhedron_le_set
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    (Fin.appendEquiv n p) '' real_mixed_polyhedron A G b =
      primal_feasible_region (mixedConstraintMatrix A G) b := by
  exact (Fin.appendEquiv n p).image_symm_image _

/-- If the inner real mixed polyhedron is nonempty, it is contained in the outer one exactly
when each outer row has a componentwise nonnegative multiplier on the inner rows that
reproduces both coefficient blocks and gives a weighted inner bound at most the outer bound. -/
theorem real_mixed_polyhedron.subset_iff_row_certificate
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (hP₁_nonempty : (real_mixed_polyhedron A₁ G₁ b₁).Nonempty) :
    real_mixed_polyhedron A₁ G₁ b₁ ⊆ real_mixed_polyhedron A₂ G₂ b₂ ↔
      ∀ i : Fin m₂,
        ∃ u : Fin m₁ → ℝ,
          ∃ hu_nonneg : 0 ≤ u,
            u ᵥ* A₁ = A₂ i ∧
              u ᵥ* G₁ = G₂ i ∧
              u ⬝ᵥ b₁ ≤ b₂ i := by
  constructor
  · intro hsubset
    -- Flatten one feasible mixed point to supply the nonemptiness premise for Farkas' lemma.
    obtain ⟨xy₀, hxy₀⟩ := hP₁_nonempty
    have hflat_nonempty :
        (primal_feasible_region (mixedConstraintMatrix A₁ G₁) b₁).Nonempty := by
      refine ⟨Fin.append xy₀.1 xy₀.2, ?_⟩
      rw [mem_primal_feasible_region_iff, mixedConstraintMatrix_mulVec_append]
      exact mem_real_mixed_polyhedron_iff.mp hxy₀
    intro i
    have hvalid :
        ∀ ⦃z : Fin (n + p) → ℝ⦄,
          z ∈ primal_feasible_region (mixedConstraintMatrix A₁ G₁) b₁ →
            mixedConstraintMatrix A₂ G₂ i ⬝ᵥ z ≤ b₂ i := by
      -- Pull a flattened point back to mixed coordinates and apply the assumed inclusion.
      intro z hz
      have hz_image :
          z ∈ (Fin.appendEquiv n p) '' real_mixed_polyhedron A₁ G₁ b₁ := by
        rw [image_real_mixed_polyhedron_eq_polyhedron_le_set]
        exact hz
      obtain ⟨xy, hxy, rfl⟩ := hz_image
      have hi := (mem_real_mixed_polyhedron_iff.mp (hsubset hxy)) i
      calc
        mixedConstraintMatrix A₂ G₂ i ⬝ᵥ Fin.append xy.1 xy.2 =
            (mixedConstraintMatrix A₂ G₂ *ᵥ Fin.append xy.1 xy.2) i := by rfl
        _ = (A₂ *ᵥ xy.1 + G₂ *ᵥ xy.2) i :=
          congrFun (mixedConstraintMatrix_mulVec_append A₂ G₂ xy.1 xy.2) i
        _ ≤ b₂ i := hi
    obtain ⟨u, hu_nonneg, hu_row, hu_rhs⟩ :=
      exists_nonneg_row_multiplier_of_valid_inequality
        (mixedConstraintMatrix A₁ G₁) b₁ (mixedConstraintMatrix A₂ G₂ i) (b₂ i)
        hflat_nonempty hvalid
    -- Restrict the flattened row identity to each of the two coordinate blocks.
    have hu_A : u ᵥ* A₁ = A₂ i := by
      ext j
      have hj := congrFun hu_row (Fin.castAdd p j)
      simpa [mixedConstraintMatrix, Matrix.vecMul, dotProduct] using hj
    have hu_G : u ᵥ* G₁ = G₂ i := by
      ext j
      have hj := congrFun hu_row (Fin.natAdd n j)
      simpa [mixedConstraintMatrix, Matrix.vecMul, dotProduct] using hj
    exact ⟨u, hu_nonneg, hu_A, hu_G, hu_rhs⟩
  · intro hcertificate xy hxy
    rw [mem_real_mixed_polyhedron_iff]
    have hinner := mem_real_mixed_polyhedron_iff.mp hxy
    intro i
    obtain ⟨u, hu_nonneg, hu_A, hu_G, hu_rhs⟩ := hcertificate i
    -- Weight the inner system by the nonnegative certificate and identify its two blocks.
    have hweighted :
        u ⬝ᵥ (A₁ *ᵥ xy.1 + G₁ *ᵥ xy.2) ≤ u ⬝ᵥ b₁ :=
      dotProduct_le_dotProduct_of_nonneg_left hinner hu_nonneg
    calc
      (A₂ *ᵥ xy.1 + G₂ *ᵥ xy.2) i =
          (A₂ i) ⬝ᵥ xy.1 + (G₂ i) ⬝ᵥ xy.2 := by rfl
      _ = (u ᵥ* A₁) ⬝ᵥ xy.1 + (u ᵥ* G₁) ⬝ᵥ xy.2 := by rw [hu_A, hu_G]
      _ = u ⬝ᵥ (A₁ *ᵥ xy.1) + u ⬝ᵥ (G₁ *ᵥ xy.2) := by
        rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ (A₁ *ᵥ xy.1 + G₁ *ᵥ xy.2) := by rw [dotProduct_add]
      _ ≤ u ⬝ᵥ b₁ := hweighted
      _ ≤ b₂ i := hu_rhs

/-- Every explicit mixed-system presentation `real_mixed_polyhedron A G b` defines a mixed
polyhedron whose flattened presentation uses the block matrix `mixedConstraintMatrix A G`. -/
theorem is_mixed_polyhedron_real_mixed_polyhedron
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    is_mixed_polyhedron (real_mixed_polyhedron A G b) := by
  rw [is_mixed_polyhedron_iff, is_polyhedron_iff]
  refine ⟨m, mixedConstraintMatrix A G, b, ?_⟩
  exact image_real_mixed_polyhedron_eq_polyhedron_le_set A G b

variable {n p : ℕ}

/-- A set `P'` is a linear relaxation of `S` if it contains `S` and is a real mixed polyhedron
of the form `real_mixed_polyhedron A G b` for a finite block system. -/
structure IsLinearRelaxation
    (S : Set (MixedRealPoint n p))
    (P' : Set (MixedRealPoint n p)) : Prop where
  presentation :
    ∃ m : ℕ,
      ∃ A : Matrix (Fin m) (Fin n) ℝ,
        ∃ G : Matrix (Fin m) (Fin p) ℝ,
          ∃ b : Fin m → ℝ, P' = real_mixed_polyhedron A G b
  subset : S ⊆ P'

/-- Construct `IsLinearRelaxation S P'` from an explicit mixed-system presentation of `P'` and the
containment `S ⊆ P'`. -/
@[expose]
def IsLinearRelaxation.ofPresentation
    (S : Set (MixedRealPoint n p))
    (P' : Set (MixedRealPoint n p))
    (m : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (hP' : P' = real_mixed_polyhedron A G b)
    (hSP' : S ⊆ P') :
    IsLinearRelaxation S P' :=
  { presentation := ⟨m, A, G, b, hP'⟩
    subset := hSP' }

namespace IsLinearRelaxation

/-- Every linear relaxation is, in particular, a mixed polyhedron. -/
theorem isMixedPolyhedron
    (S : Set (MixedRealPoint n p))
    (P' : Set (MixedRealPoint n p))
    (hP' : IsLinearRelaxation S P') :
    is_mixed_polyhedron P' := by
  rcases hP'.presentation with ⟨m, A, G, b, rfl⟩
  exact is_mixed_polyhedron_real_mixed_polyhedron A G b

private def nonnegativeIntegerBlock
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m + (n + p))) (Fin n) ℝ :=
  fun row col ↦
    Fin.addCases
      (fun i ↦ A i col)
      (Fin.addCases (fun j ↦ if col = j then -1 else 0) (fun _ ↦ 0))
      row

private def nonnegativeContinuousBlock
    {m n p : ℕ}
    (G : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin (m + (n + p))) (Fin p) ℝ :=
  fun row col ↦
    Fin.addCases
      (fun i ↦ G i col)
      (Fin.addCases (fun _ ↦ 0) (fun j ↦ if col = j then -1 else 0))
      row

private def nonnegativeRhs
    {m n p : ℕ}
    (b : Fin m → ℝ) :
    Fin (m + (n + p)) → ℝ :=
  Fin.addCases b (fun _ ↦ 0)

private theorem nonnegativeConstraints_le_iff
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (xy : MixedRealPoint n p) :
    nonnegativeIntegerBlock A *ᵥ xy.1 + nonnegativeContinuousBlock G *ᵥ xy.2 ≤
        nonnegativeRhs b ↔
      A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧ 0 ≤ xy.1 ∧ 0 ≤ xy.2 := by
  constructor
  · intro hxy
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hrow := hxy (Fin.castAdd (n + p) i)
      simpa [nonnegativeIntegerBlock, nonnegativeContinuousBlock, nonnegativeRhs,
        Matrix.mulVec, dotProduct] using hrow
    · intro j
      have hrow := hxy (Fin.natAdd m (Fin.castAdd p j))
      exact neg_nonpos.mp (by
        simpa [nonnegativeIntegerBlock, nonnegativeContinuousBlock, nonnegativeRhs,
          Matrix.mulVec, dotProduct] using hrow)
    · intro j
      have hrow := hxy (Fin.natAdd m (Fin.natAdd n j))
      exact neg_nonpos.mp (by
        simpa [nonnegativeIntegerBlock, nonnegativeContinuousBlock, nonnegativeRhs,
          Matrix.mulVec, dotProduct] using hrow)
  · rintro ⟨hineq, hx_nonneg, hy_nonneg⟩
    intro row
    refine Fin.addCases ?_ ?_ row
    · intro i
      simpa [nonnegativeIntegerBlock, nonnegativeContinuousBlock, nonnegativeRhs,
        Matrix.mulVec, dotProduct] using hineq i
    · refine Fin.addCases ?_ ?_
      · intro j
        simpa [nonnegativeIntegerBlock, nonnegativeContinuousBlock, nonnegativeRhs,
          Matrix.mulVec, dotProduct] using neg_nonpos.mpr (hx_nonneg j)
      · intro j
        simpa [nonnegativeIntegerBlock, nonnegativeContinuousBlock, nonnegativeRhs,
          Matrix.mulVec, dotProduct] using neg_nonpos.mpr (hy_nonneg j)

private theorem lpFeasibleSet_eq_augmentedPolyhedron
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    lp_relaxation_feasible_set A G b =
      real_mixed_polyhedron
        (nonnegativeIntegerBlock A)
        (nonnegativeContinuousBlock G)
        (nonnegativeRhs b) := by
  ext xy
  rw [mem_lp_relaxation_feasible_set_iff, mem_real_mixed_polyhedron_iff,
    nonnegativeConstraints_le_iff]

/-- For arbitrary real coefficient data `A`, `G`, and `b`, the natural LP feasible region
is a linear relaxation of the mixed-integer feasible region. Appending the nonnegativity
constraints on both coordinate blocks gives a finite mixed-polyhedron presentation. -/
theorem lpRelaxation
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    IsLinearRelaxation (milp_feasible_set A G b) (lp_relaxation_feasible_set A G b) := by
  exact
    IsLinearRelaxation.ofPresentation
      (milp_feasible_set A G b)
      (lp_relaxation_feasible_set A G b)
      (m + (n + p))
      (nonnegativeIntegerBlock A)
      (nonnegativeContinuousBlock G)
      (nonnegativeRhs b)
      (lpFeasibleSet_eq_augmentedPolyhedron A G b)
      (milp_feasible_set_subset_lp_relaxation_feasible_set A G b)

end IsLinearRelaxation

/-- Unfolding equation for `IsLinearRelaxation`, exposing the mixed-system presentation and the
containment `S ⊆ P'`. -/
theorem isLinearRelaxation_iff
    (S : Set (MixedRealPoint n p))
    (P' : Set (MixedRealPoint n p)) :
    IsLinearRelaxation S P' ↔
      ∃ m : ℕ,
        ∃ A : Matrix (Fin m) (Fin n) ℝ,
          ∃ G : Matrix (Fin m) (Fin p) ℝ,
            ∃ b : Fin m → ℝ, P' = real_mixed_polyhedron A G b ∧ S ⊆ P' := by
  constructor
  · intro hP'
    rcases hP'.presentation with ⟨m, A, G, b, hPresentation⟩
    exact ⟨m, A, G, b, hPresentation, hP'.subset⟩
  · rintro ⟨m, A, G, b, hPresentation, hSubset⟩
    exact IsLinearRelaxation.ofPresentation S P' m A G b hPresentation hSubset

section

variable {m n p : ℕ}

/-- The rational mixed polyhedron
`{(x, y) : ℝ^n × ℝ^p | A x + G y ≤ b}` attached to rational data `A`, `G`, and `b`. -/
@[expose] def rational_mixed_polyhedron
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) :
    Set (MixedRealPoint n p) :=
  {xy |
    (A.map (Rat.castHom ℝ)) *ᵥ xy.1 + (G.map (Rat.castHom ℝ)) *ᵥ xy.2 ≤ fun i ↦ (b i : ℝ)}

/-- Membership in `rational_mixed_polyhedron A G b` is exactly the inequality system
`A x + G y ≤ b` after coercing the rational data to `ℝ`. -/
theorem mem_rational_mixed_polyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    {xy : MixedRealPoint n p} :
    xy ∈ rational_mixed_polyhedron A G b ↔
      (A.map (Rat.castHom ℝ)) *ᵥ xy.1 + (G.map (Rat.castHom ℝ)) *ᵥ xy.2 ≤
        fun i ↦ (b i : ℝ) :=
  Iff.rfl

/-- Lifting a rational matrix polyhedron to a mixed space with no continuous coordinates
gives the rational mixed polyhedron with an empty continuous block. -/
theorem MixedInteger.pureSet_rationalPolyhedron
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    MixedInteger.pureSet (rational_matrix_polyhedron A b) =
      rational_mixed_polyhedron A (0 : Matrix (Fin m) (Fin 0) ℚ) b := by
  ext xy
  rcases xy with ⟨x, y⟩
  have hy : y = 0 := Subsingleton.elim _ _
  simp [MixedInteger.pureSet, mem_rational_matrix_polyhedron, mem_rational_mixed_polyhedron_iff, hy]

/-- Flattening a rational mixed polyhedron with an empty continuous block recovers
the rational matrix polyhedron on the first coordinates. -/
theorem MixedInteger.image_appendEquiv_rationalPolyhedron_zero
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin 0) ℚ)
    (b : Fin m → ℚ) :
    Fin.appendEquiv n 0 '' rational_mixed_polyhedron A G b = rational_matrix_polyhedron A b := by
  have hG : G = 0 := by
    ext i j
    exact Fin.elim0 j
  rw [hG, ← MixedInteger.pureSet_rationalPolyhedron, MixedInteger.image_appendEquiv_pureSet]

/-- The nonnegative mixed polyhedron
`{(x, y) ∈ ℝ^n × ℝ^p | A x + G y ≤ b, x ≥ 0, y ≥ 0}` attached to rational data `A`,
`G`, and `b`, with both coordinate blocks in their nonnegative orthants. -/
@[expose] def nonnegative_rational_mixed_polyhedron
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) : Set (MixedRealPoint n p) :=
  {xy | xy ∈ rational_mixed_polyhedron A G b ∧ 0 ≤ xy.1 ∧ 0 ≤ xy.2}

/-- Membership in the nonnegative rational mixed polyhedron means satisfying the cast
linear inequalities and coordinatewise nonnegativity in both blocks. -/
theorem nonnegative_rational_mixed_polyhedron_mem_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ} {xy : MixedRealPoint n p} :
    xy ∈ nonnegative_rational_mixed_polyhedron A G b ↔
      ((A.map (Rat.castHom ℝ)) *ᵥ xy.1 + (G.map (Rat.castHom ℝ)) *ᵥ xy.2 ≤
        fun i ↦ (b i : ℝ)) ∧ 0 ≤ xy.1 ∧ 0 ≤ xy.2 :=
  Iff.rfl

/-- The mixed-integer points of the nonnegative rational system satisfy `A x + G y ≤ b`
after casting to `ℝ`, coordinatewise nonnegativity in both blocks, and integrality of `x`. -/
theorem mem_nonnegative_rational_mixed_integer_points_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    {xy : MixedRealPoint n p} :
    xy ∈ mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b) ↔
      ((A.map (Rat.castHom ℝ)) *ᵥ xy.1 + (G.map (Rat.castHom ℝ)) *ᵥ xy.2 ≤
          fun i ↦ (b i : ℝ)) ∧
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ xy.1 ∈ integerVectors n := by
  rw [mem_mixed_integer_points_iff, nonnegative_rational_mixed_polyhedron_mem_iff,
    mem_mixed_integer_lattice_iff]
  constructor
  · rintro ⟨hPoly, hx_integer⟩
    exact ⟨hPoly.1, hPoly.2.1, hPoly.2.2, hx_integer⟩
  · rintro ⟨hMixed, hx_nonneg, hy_nonneg, hx_integer⟩
    exact ⟨⟨hMixed, hx_nonneg, hy_nonneg⟩, hx_integer⟩

/-- The rational mixed-integer feasible region consists of the mixed-integer points
of the nonnegative rational mixed polyhedron. -/
theorem rationalMixedIntegerLinearSet_eq_mixed_integer_points
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) :
    rationalMixedIntegerLinearSet A G b =
      mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b) := by
  ext xy
  rw [mem_mixed_integer_points_iff, nonnegative_rational_mixed_polyhedron_mem_iff]
  exact mem_milp_feasible_set_iff_mem_mixed_integer_lattice.trans
    ⟨fun ⟨h, hx, hy, hz⟩ ↦ ⟨⟨h, hx, hy⟩, hz⟩,
      fun ⟨⟨h, hx, hy⟩, hz⟩ ↦ ⟨h, hx, hy, hz⟩⟩

/-- A subset of the mixed space is a rational mixed polyhedron when its image under
coordinate concatenation is a rational polyhedron. -/
@[expose] def is_rational_mixed_polyhedron (P : Set (MixedRealPoint n p)) : Prop :=
  is_rational_polyhedron ((Fin.appendEquiv n p) '' P)

/-- Rational mixed polyhedra are exactly the sets defined by finite rational two-block
inequality systems. -/
theorem is_rational_mixed_polyhedron_iff
    {P : Set (MixedRealPoint n p)} :
    is_rational_mixed_polyhedron P ↔
      ∃ m : ℕ,
        ∃ A : Matrix (Fin m) (Fin n) ℚ,
          ∃ G : Matrix (Fin m) (Fin p) ℚ,
            ∃ b : Fin m → ℚ,
              P = rational_mixed_polyhedron A G b := by
  change is_rational_polyhedron ((Fin.appendEquiv n p) '' P) ↔ _
  rw [is_rational_polyhedron_iff]
  constructor
  · rintro ⟨m, M, b, hP⟩
    -- Split every flat rational row into its integer and continuous coordinate blocks.
    let A : Matrix (Fin m) (Fin n) ℚ := Matrix.of fun i j ↦ M i (Fin.castAdd p j)
    let G : Matrix (Fin m) (Fin p) ℚ := Matrix.of fun i j ↦ M i (Fin.natAdd n j)
    refine ⟨m, A, G, b, Set.ext fun xy ↦ ?_⟩
    have hmatrix :
        mixedConstraintMatrix (A.map (Rat.castHom ℝ)) (G.map (Rat.castHom ℝ)) =
          M.map (Rat.castHom ℝ) := by
      ext i j
      refine Fin.addCases ?_ ?_ j
      · intro k
        simp [mixedConstraintMatrix, Matrix.map_apply, A]
      · intro k
        simp [mixedConstraintMatrix, Matrix.map_apply, G]
    constructor
    · intro hxy
      have hflat : Fin.appendEquiv n p xy ∈ (Fin.appendEquiv n p) '' P :=
        ⟨xy, hxy, rfl⟩
      rw [hP, mem_rational_matrix_polyhedron] at hflat
      rw [mem_rational_mixed_polyhedron_iff, ← mixedConstraintMatrix_mulVec_append,
        hmatrix]
      simpa [Fin.appendEquiv] using hflat
    · intro hxy
      have hflat : Fin.appendEquiv n p xy ∈ (Fin.appendEquiv n p) '' P := by
        rw [hP]
        rw [mem_rational_matrix_polyhedron]
        rw [mem_rational_mixed_polyhedron_iff] at hxy
        have hxy' := hxy
        rw [← mixedConstraintMatrix_mulVec_append] at hxy'
        rw [← hmatrix]
        simpa [Fin.appendEquiv] using hxy'
      rcases hflat with ⟨xy', hxy'P, heq⟩
      exact (Fin.appendEquiv n p).injective heq ▸ hxy'P
  · rintro ⟨m, A, G, b, rfl⟩
    -- Join the two rational blocks to obtain the canonical flat presentation.
    let M : Matrix (Fin m) (Fin (n + p)) ℚ := Matrix.of fun i ↦ Fin.addCases (A i) (G i)
    refine ⟨m, M, b, ?_⟩
    have hmatrix :
        M.map (Rat.castHom ℝ) =
          mixedConstraintMatrix (A.map (Rat.castHom ℝ)) (G.map (Rat.castHom ℝ)) := by
      ext i j
      refine Fin.addCases ?_ ?_ j
      · intro k
        simp [M, mixedConstraintMatrix, Matrix.map_apply]
      · intro k
        simp [M, mixedConstraintMatrix, Matrix.map_apply]
    have hreal :
        rational_mixed_polyhedron A G b =
          real_mixed_polyhedron (A.map (Rat.castHom ℝ)) (G.map (Rat.castHom ℝ))
            (fun i ↦ (b i : ℝ)) := by
      ext xy
      rw [mem_rational_mixed_polyhedron_iff, mem_real_mixed_polyhedron_iff]
    change _ = primal_feasible_region (M.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))
    rw [hreal, image_real_mixed_polyhedron_eq_polyhedron_le_set, hmatrix]

/-- The augmented integer-block matrix adds the nonnegativity rows
`-I x ≤ 0` below the original mixed system. -/
private def nonnegativeRationalMixedWitnessA
    (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin (m + (n + p))) (Fin n) ℚ :=
  Matrix.of fun i ↦
    Fin.addCases
      (fun r j ↦ A r j)
      (Fin.addCases
        (fun i' j ↦ if j = i' then -1 else 0)
        (fun _ _ ↦ 0))
      i

/-- The augmented continuous-block matrix adds the nonnegativity rows
`-I y ≤ 0` below the original mixed system. -/
private def nonnegativeRationalMixedWitnessG
    (G : Matrix (Fin m) (Fin p) ℚ) :
    Matrix (Fin (m + (n + p))) (Fin p) ℚ :=
  Matrix.of fun i ↦
    Fin.addCases
      (fun r j ↦ G r j)
      (Fin.addCases
        (fun _ _ ↦ 0)
        (fun i' j ↦ if j = i' then -1 else 0))
      i

/-- The augmented right-hand side appends zeros for the nonnegativity
rows. -/
private def nonnegativeRationalMixedWitnessRhs
    (b : Fin m → ℚ) :
    Fin (m + (n + p)) → ℚ :=
  Fin.addCases b (Fin.addCases (fun _ ↦ 0) (fun _ ↦ 0))

/-- The augmented witness inequalities are exactly the original mixed
system together with the coordinatewise nonnegativity constraints. -/
private theorem nonnegativeRationalMixedWitness_le_iff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ)
    (xy : MixedRealPoint n p) :
    (((nonnegativeRationalMixedWitnessA A).map (Rat.castHom ℝ)) *ᵥ xy.1 +
        ((nonnegativeRationalMixedWitnessG G).map (Rat.castHom ℝ)) *ᵥ xy.2 ≤
      fun i ↦ (nonnegativeRationalMixedWitnessRhs b i : ℝ)) ↔
      ((A.map (Rat.castHom ℝ)) *ᵥ xy.1 + (G.map (Rat.castHom ℝ)) *ᵥ xy.2 ≤
          fun i ↦ (b i : ℝ)) ∧
        0 ≤ xy.1 ∧ 0 ≤ xy.2 := by
  constructor
  · intro hxy
    refine ⟨?_, ?_, ?_⟩
    · intro i
      -- Restrict the augmented system to its leading block to recover `A x + G y ≤ b`.
      have hrow := hxy (Fin.castAdd (n + p) i)
      simpa [nonnegativeRationalMixedWitnessA, nonnegativeRationalMixedWitnessG,
        nonnegativeRationalMixedWitnessRhs, Matrix.mulVec, Matrix.map_apply, Fin.addCases_left,
          Fin.addCases_right, dotProduct] using hrow
    · intro j
      -- The first auxiliary block is the row `-x j ≤ 0`.
      have hrow := hxy (Fin.natAdd m (Fin.castAdd p j))
      have hsum :
          ∑ x : Fin n, (((if x = j then (-1 : ℚ) else 0 : ℚ) : ℝ) * xy.1 x) = -xy.1 j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hx
          simp [hx]
        · simp
      exact neg_nonpos.mp <| by
        simpa [nonnegativeRationalMixedWitnessA, nonnegativeRationalMixedWitnessG,
          nonnegativeRationalMixedWitnessRhs, Matrix.mulVec, Matrix.map_apply, Fin.addCases_left,
          Fin.addCases_right, dotProduct, hsum] using hrow
    · intro j
      -- The second auxiliary block is the row `-y j ≤ 0`.
      have hrow := hxy (Fin.natAdd m (Fin.natAdd n j))
      have hsum :
          ∑ x : Fin p, (((if x = j then (-1 : ℚ) else 0 : ℚ) : ℝ) * xy.2 x) = -xy.2 j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hx
          simp [hx]
        · simp
      exact neg_nonpos.mp <| by
        simpa [nonnegativeRationalMixedWitnessA, nonnegativeRationalMixedWitnessG,
          nonnegativeRationalMixedWitnessRhs, Matrix.mulVec, Matrix.map_apply, Fin.addCases_left,
          Fin.addCases_right, dotProduct, hsum] using hrow
  · rintro ⟨hineq, hx_nonneg, hy_nonneg⟩
    intro row
    refine Fin.addCases ?_ ?_ row
    · intro i
      -- The original rows come directly from `hineq`.
      simpa [nonnegativeRationalMixedWitnessA, nonnegativeRationalMixedWitnessG,
        nonnegativeRationalMixedWitnessRhs, Matrix.mulVec, Matrix.map_apply, Fin.addCases_left,
          Fin.addCases_right, dotProduct] using hineq i
    · refine Fin.addCases ?_ ?_
      · intro j
        -- The appended `x`-block rows encode `0 ≤ xy.1`.
        have hsum :
            ∑ x : Fin n, (((if x = j then (-1 : ℚ) else 0 : ℚ) : ℝ) * xy.1 x) = -xy.1 j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hx
            simp [hx]
          · simp
        simpa [nonnegativeRationalMixedWitnessA, nonnegativeRationalMixedWitnessG,
          nonnegativeRationalMixedWitnessRhs, Matrix.mulVec, Matrix.map_apply, Fin.addCases_left,
          Fin.addCases_right, dotProduct, hsum] using
          (neg_nonpos.mpr (hx_nonneg j) : -xy.1 j ≤ 0)
      · intro j
        -- The appended `y`-block rows encode `0 ≤ xy.2`.
        have hsum :
            ∑ x : Fin p, (((if x = j then (-1 : ℚ) else 0 : ℚ) : ℝ) * xy.2 x) = -xy.2 j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hx
            simp [hx]
          · simp
        simpa [nonnegativeRationalMixedWitnessA, nonnegativeRationalMixedWitnessG,
          nonnegativeRationalMixedWitnessRhs, Matrix.mulVec, Matrix.map_apply, Fin.addCases_left,
          Fin.addCases_right, dotProduct, hsum] using
          (neg_nonpos.mpr (hy_nonneg j) : -xy.2 j ≤ 0)

/-- The nonnegative mixed system is exactly the rational mixed polyhedron obtained by
appending the `x ≥ 0` and `y ≥ 0` rows to the original system. -/
private theorem nonnegativeRationalMixedPolyhedron_eq_augmentedWitness
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) :
    nonnegative_rational_mixed_polyhedron A G b =
      rational_mixed_polyhedron
        (nonnegativeRationalMixedWitnessA A)
        (nonnegativeRationalMixedWitnessG G)
        (nonnegativeRationalMixedWitnessRhs b) := by
  ext xy
  simpa [nonnegative_rational_mixed_polyhedron, mem_rational_mixed_polyhedron_iff] using
    (nonnegativeRationalMixedWitness_le_iff A G b xy).symm

/-- The nonnegative rational mixed system
`A x + G y ≤ b`, `x ≥ 0`, `y ≥ 0` is a rational mixed polyhedron. -/
theorem nonnegative_rational_mixed_polyhedron_is_rational_mixed_polyhedron
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) :
    is_rational_mixed_polyhedron (nonnegative_rational_mixed_polyhedron A G b) := by
  refine (is_rational_mixed_polyhedron_iff).2 ?_
  refine ⟨m + (n + p), nonnegativeRationalMixedWitnessA A, nonnegativeRationalMixedWitnessG G,
    nonnegativeRationalMixedWitnessRhs b, ?_⟩
  exact nonnegativeRationalMixedPolyhedron_eq_augmentedWitness A G b

end

-- The exposed system projection reduces through this private column concatenation.
set_option backward.privateInPublic true in
/-- The rational matrix obtained by placing the columns of `B` after those of `A`. -/
private def realBlockMatrix
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin p) ℚ) :
    Matrix (Fin m) (Fin (n + p)) ℚ :=
  fun i ↦ Fin.append (A i) (B i)

/-- After casting the concatenated rational matrix to the reals, multiplication by
`Fin.append x y` is the sum of the cast block products. -/
private theorem realBlockMatrix_mulVec_append
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin p) ℚ)
    (x : Fin n → ℝ)
    (y : Fin p → ℝ) :
    (realBlockMatrix A B).map (Rat.castHom ℝ) *ᵥ Fin.append x y =
      (A.map (Rat.castHom ℝ)) *ᵥ x + (B.map (Rat.castHom ℝ)) *ᵥ y := by
  ext i
  simp [realBlockMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

-- Expose the projection equation while keeping the block matrix name private.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The projection onto the `x`-coordinates of the mixed-integer linear system
`A x + B y + C z ≤ d`, expressed as the canonical projection of the mixed-integer points of its
lifted rational mixed polyhedron. -/
@[expose] def mixed_integer_linear_projection
    {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin p) ℚ)
    (C : Matrix (Fin m) (Fin q) ℚ)
    (d : Fin m → ℚ) : Set (Fin n → ℝ) :=
  mixed_integer_x_projection (rational_mixed_polyhedron C (realBlockMatrix A B) d)

/-- Membership in `mixed_integer_linear_projection A B C d` is equivalent to the existence of
auxiliary real variables `y` and auxiliary integer variables `z` satisfying
`A x + B y + C z ≤ d`. -/
theorem mem_mixed_integer_linear_projection_iff
    {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ}
    {B : Matrix (Fin m) (Fin p) ℚ}
    {C : Matrix (Fin m) (Fin q) ℚ}
    {d : Fin m → ℚ}
    {x : Fin n → ℝ} :
    x ∈ mixed_integer_linear_projection A B C d ↔
      ∃ y : Fin p → ℝ, ∃ z : Fin q → ℤ,
        ((A.map (Rat.castHom ℝ)) *ᵥ x +
            (B.map (Rat.castHom ℝ)) *ᵥ y +
            (C.map (Rat.castHom ℝ)) *ᵥ (fun j ↦ (z j : ℝ))) ≤
          fun i ↦ (d i : ℝ) := by
  rw [mixed_integer_linear_projection, mem_mixed_integer_x_projection_iff]
  constructor
  · rintro ⟨y, z, hxyz⟩
    rw [mem_rational_mixed_polyhedron_iff] at hxyz
    refine ⟨y, z, ?_⟩
    rw [realBlockMatrix_mulVec_append A B x y] at hxyz
    simpa [add_assoc, add_left_comm, add_comm] using hxyz
  · rintro ⟨y, z, hxyz⟩
    refine ⟨y, z, ?_⟩
    rw [mem_rational_mixed_polyhedron_iff]
    rw [realBlockMatrix_mulVec_append A B x y]
    simpa [add_assoc, add_left_comm, add_comm] using hxyz

/-- A set `S ⊆ ℝ^n` is mixed integer linear representable when it is the `x`-projection
of the mixed-integer points of some rational mixed polyhedron `P ⊆ ℝ^q × ℝ^(n+p)`. -/
@[expose] def is_mixed_integer_linear_representable
    {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ p q : ℕ,
    ∃ P : Set (MixedRealPoint q (n + p)),
      is_rational_mixed_polyhedron P ∧ S = mixed_integer_x_projection P

/-- A set is mixed integer linear representable exactly when it is the `x`-projection of the
mixed-integer points of a rational mixed polyhedron in a larger mixed space. -/
theorem is_mixed_integer_linear_representable_iff
    {n : ℕ} {S : Set (Fin n → ℝ)} :
    is_mixed_integer_linear_representable S ↔
      ∃ p q : ℕ,
        ∃ P : Set (MixedRealPoint q (n + p)),
          is_rational_mixed_polyhedron P ∧ S = mixed_integer_x_projection P := Iff.rfl

/-- A rational matrix polyhedron is mixed-integer linear representable with no auxiliary
integer or real variables. -/
theorem RationalMatrixPolyhedron.isMixedIntegerLinearRepresentable
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    is_mixed_integer_linear_representable (rational_matrix_polyhedron A b) := by
  rw [is_mixed_integer_linear_representable_iff]
  let P0 : Set (MixedRealPoint 0 (n + 0)) :=
    rational_mixed_polyhedron (0 : Matrix (Fin m) (Fin 0) ℚ) A b
  refine ⟨0, 0, P0, is_rational_mixed_polyhedron_iff.mpr ⟨m, 0, A, b, rfl⟩, ?_⟩
  ext x
  rw [mem_rational_matrix_polyhedron, mem_mixed_integer_x_projection_iff]
  have hmem (y : Fin 0 → ℝ) (z : Fin 0 → ℤ) :
      ((fun j ↦ (z j : ℝ)), Fin.append x y) ∈ P0 ↔
        (A.map (Rat.castHom ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ) := by
    have hy : Fin.append x y = x := by
      funext i
      simpa using Fin.append_left x y i
    change ((fun j ↦ (z j : ℝ)), Fin.append x y) ∈
      rational_mixed_polyhedron (0 : Matrix (Fin m) (Fin 0) ℚ) A b ↔ _
    rw [mem_rational_mixed_polyhedron_iff]
    simp [hy]
  exact ⟨fun hx ↦ ⟨0, 0, (hmem 0 0).2 hx⟩, fun ⟨y, z, hx⟩ ↦ (hmem y z).1 hx⟩

end MixedPolyhedron

section

variable {m n : ℕ}

/-- The nonnegative polyhedron defined by the matrix inequalities `A x ≥ b`. -/
@[expose] def nonnegativePolyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | b ≤ A *ᵥ x ∧ 0 ≤ x}

/-- Membership in `nonnegativePolyhedron A b` is exactly the conjunction of the inequalities
`A x ≥ b` and coordinatewise nonnegativity. -/
theorem mem_nonnegativePolyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {x : Fin n → ℝ} :
    x ∈ nonnegativePolyhedron A b ↔ b ≤ A *ᵥ x ∧ 0 ≤ x :=
  Iff.rfl

/-- `nonnegativePolyhedron A b` is convex because both the matrix
system `b ≤ A *ᵥ x` and the coordinatewise nonnegativity constraints are preserved by convex
combinations. -/
lemma convex_nonnegativePolyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    Convex ℝ (nonnegativePolyhedron A b) := by
  intro x hx y hy a c ha hc hac
  rw [mem_nonnegativePolyhedron_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · -- Combine the row inequalities linearly and use `a + c = 1`.
    intro i
    have hx_i : b i ≤ (A *ᵥ x) i := hx.1 i
    have hy_i : b i ≤ (A *ᵥ y) i := hy.1 i
    calc
      b i = a * b i + c * b i := by rw [← add_mul, hac, one_mul]
      _ ≤ a * (A *ᵥ x) i + c * (A *ᵥ y) i := by
        exact add_le_add (mul_le_mul_of_nonneg_left hx_i ha) (mul_le_mul_of_nonneg_left hy_i hc)
      _ = (A *ᵥ (a • x + c • y)) i := by
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        calc
          a * ∑ j, A i j * x j + c * ∑ j, A i j * y j
              = ∑ j, (a * (A i j * x j) + c * (A i j * y j)) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          _ = ∑ j, A i j * (a • x + c • y) j := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                simp [Pi.smul_apply]
                ring
  · -- Coordinatewise nonnegativity is preserved termwise.
    intro j
    exact add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hc (hy.2 j))

end

/-- The first-coordinate projection of the polyhedron
`{(x, z) | A *ᵥ x + B *ᵥ z = b ∧ z ≥ 0}` is the set of `x` satisfying
`u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b` for every multiplier `u` with `u ᵥ* B ≥ 0`. -/
theorem polyhedron_x_projection_image_eq_forall_nonneg_multipliers
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    Prod.fst '' {xz : (Fin n → ℝ) × (Fin p → ℝ) |
      A *ᵥ xz.1 + B *ᵥ xz.2 = b ∧ 0 ≤ xz.2} =
      {x : Fin n → ℝ | ∀ u : Fin m → ℝ, 0 ≤ u ᵥ* B → u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b} := by
  ext x
  rw [mem_image_fst_iff]
  change (∃ z : Fin p → ℝ, A *ᵥ x + B *ᵥ z = b ∧ 0 ≤ z) ↔
    ∀ u : Fin m → ℝ, 0 ≤ u ᵥ* B → u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b
  -- Apply the Farkas alternative to the negated residual system
  -- `(-B) *ᵥ z = -(b - A *ᵥ x)` with `z ≥ 0`.
  have h_residual_feasible :
      (∃ z : Fin p → ℝ, B *ᵥ z = b - A *ᵥ x ∧ 0 ≤ z) ↔
        ∀ u : Fin m → ℝ, 0 ≤ u ᵥ* B → 0 ≤ u ⬝ᵥ (b - A *ᵥ x) := by
    have h_farkas :=
      feasible_nonnegative_linear_system_iff_nonpositive_row_multipliers
        (-B) (-(b - A *ᵥ x))
    have h_left :
        (∃ z : Fin p → ℝ, (-B) *ᵥ z = -(b - A *ᵥ x) ∧ 0 ≤ z) ↔
          (∃ z : Fin p → ℝ, B *ᵥ z = b - A *ᵥ x ∧ 0 ≤ z) := by
      constructor
      · rintro ⟨z, hz, hz_nonneg⟩
        refine ⟨z, ?_, hz_nonneg⟩
        have hz' : -((-B) *ᵥ z) = b - A *ᵥ x := by
          simpa using congrArg Neg.neg hz
        simpa [Matrix.neg_mulVec] using hz'
      · rintro ⟨z, hz, hz_nonneg⟩
        refine ⟨z, ?_, hz_nonneg⟩
        have hz' : -(B *ᵥ z) = -(b - A *ᵥ x) := by
          simpa using congrArg Neg.neg hz
        simpa [Matrix.neg_mulVec] using hz'
    have h_right :
        (∀ u : Fin m → ℝ, u ᵥ* (-B) ≤ 0 → u ⬝ᵥ (-(b - A *ᵥ x)) ≤ 0) ↔
          ∀ u : Fin m → ℝ, 0 ≤ u ᵥ* B → 0 ≤ u ⬝ᵥ (b - A *ᵥ x) := by
      constructor
      · intro h u hu_nonneg
        have hu_neg : u ᵥ* (-B) ≤ 0 := by
          have hu' : -(u ᵥ* B) ≤ 0 := neg_nonpos.mpr hu_nonneg
          simpa [Matrix.vecMul_neg] using hu'
        have hu_eval : u ⬝ᵥ (-(b - A *ᵥ x)) ≤ 0 := h u hu_neg
        have hu_eval' : -(u ⬝ᵥ (b - A *ᵥ x)) ≤ 0 := by
          simpa [dotProduct_neg] using hu_eval
        simpa using (neg_nonneg.mpr hu_eval')
      · intro h u hu_nonpos
        have hu_nonneg : 0 ≤ u ᵥ* B := by
          have hu' : -(u ᵥ* B) ≤ 0 := by
            simpa [Matrix.vecMul_neg] using hu_nonpos
          simpa using (neg_nonneg.mpr hu')
        have hu_eval : 0 ≤ u ⬝ᵥ (b - A *ᵥ x) := h u hu_nonneg
        have hu_eval' : -(u ⬝ᵥ (b - A *ᵥ x)) ≤ 0 := neg_nonpos.mpr hu_eval
        simpa [dotProduct_neg] using hu_eval'
    exact h_left.symm.trans (h_farkas.trans h_right)
  constructor
  · intro hx
    rcases hx with ⟨z, hz_eq, hz_nonneg⟩
    -- Rewrite the original feasibility equation into the residual form
    -- needed by `h_residual_feasible`.
    have hz_residual : ∃ z : Fin p → ℝ, B *ᵥ z = b - A *ᵥ x ∧ 0 ≤ z := by
      refine ⟨z, ?_, hz_nonneg⟩
      exact eq_sub_iff_add_eq.mpr <| by
        simpa [add_comm, add_left_comm, add_assoc] using hz_eq
    -- Apply the specialized Farkas alternative, then rewrite the residual inequality back.
    intro u hu_nonneg
    have hu_residual : 0 ≤ u ⬝ᵥ (b - A *ᵥ x) := h_residual_feasible.mp hz_residual u hu_nonneg
    simpa [dotProduct_sub, sub_nonneg] using hu_residual
  · intro hx
    -- Translate the target family of valid inequalities into nonnegativity on the residual.
    have hx_residual :
        ∀ u : Fin m → ℝ, 0 ≤ u ᵥ* B → 0 ≤ u ⬝ᵥ (b - A *ᵥ x) := by
      intro u hu_nonneg
      have hu_eval : u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b := hx u hu_nonneg
      simpa [dotProduct_sub, sub_nonneg] using hu_eval
    obtain ⟨z, hz_residual_eq, hz_nonneg⟩ := h_residual_feasible.mpr hx_residual
    -- Convert residual feasibility back to the original equality-constrained projection form.
    refine ⟨z, ?_, hz_nonneg⟩
    have hz_eq : B *ᵥ z + A *ᵥ x = b := (eq_sub_iff_add_eq).mp hz_residual_eq
    simpa [add_comm, add_left_comm, add_assoc] using hz_eq

end
