/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Analysis.Convex.FinitelyGeneratedCone.Closed
public import ReasLib.Analysis.Convex.RecessionCone.BoundedSum
public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Analysis.Convex.Polytope
public import ReasLib.Analysis.Convex.RecessionCone.Dimension
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Dual
import ReasLib.LinearAlgebra.Matrix.MulVecOrder
import ReasLib.Optimization.LinearProgramming.StrictFeasibility
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Recession cones of matrix polyhedra

For a nonempty feasible region given by `A *ᵥ x ≤ b`, the recession cone is
the polyhedral cone given by `A *ᵥ r ≤ 0`. If the region is presented as a
finite convex hull plus a finitely generated cone, that cone is its recession
cone.

Adding the negative recession cone keeps precisely the inequalities whose rows
vanish on every recession direction. A gap between the dimensions of the region
and its recession cone yields a linear functional that vanishes on the cone
and varies on the region.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 3.6, 3.12, 3.18, and 4.10.
-/

public section

open scoped Matrix Pointwise

/-- Any direction with nonpositive homogeneous image under `A` is a recession direction
of the primal feasible region of `A *ᵥ x ≤ b`. -/
lemma mem_recessionCone_primal_feasible_region_of_mulVec_nonpos
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {r : Fin n → ℝ}
    (hr : A *ᵥ r ≤ 0) :
    r ∈ recessionCone ℝ (primal_feasible_region A b) := by
  rw [mem_recessionCone_iff]
  intro x hx a ha
  change A *ᵥ (x + a • r) ≤ b
  intro i
  have hx_le : (A *ᵥ x) i ≤ b i := hx i
  have hr_le : (A *ᵥ r) i ≤ 0 := hr i
  have hmul : a * (A *ᵥ r) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hr_le
  have hsum : (A *ᵥ x) i + a * (A *ᵥ r) i ≤ b i := by
    linarith
  simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using hsum

/-- The recession cone of a nonempty real matrix inequality region `A *ᵥ x ≤ b`
consists of the directions `r` satisfying `A *ᵥ r ≤ 0`. -/
theorem polyhedron_recessionCone_eq_homogeneous_solution_set
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (h_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    recessionCone ℝ (primal_feasible_region A b) = {r : Fin n → ℝ | A *ᵥ r ≤ 0} := by
  ext r
  constructor
  · intro hr
    rw [mem_recessionCone_iff] at hr
    rcases h_nonempty with ⟨x₀, hx₀⟩
    -- First control each row by testing the recession property at a fixed feasible base point.
    change A *ᵥ r ≤ 0
    intro i
    by_contra h_not_le
    have hpos : 0 < (A *ᵥ r) i := lt_of_not_ge h_not_le
    let a : ℝ := (b i - (A *ᵥ x₀) i + 1) / (A *ᵥ r) i
    have hx₀_le : (A *ᵥ x₀) i ≤ b i := hx₀ i
    have ha_nonneg : 0 ≤ a := by
      dsimp [a]
      refine div_nonneg ?_ hpos.le
      linarith
    have hxa : x₀ + a • r ∈ primal_feasible_region A b := hr hx₀ a ha_nonneg
    have hrow : (A *ᵥ x₀) i + a * (A *ᵥ r) i ≤ b i := by
      simpa [primal_feasible_region, Matrix.mulVec_add, Matrix.mulVec_smul] using hxa i
    have ha_mul : a * (A *ᵥ r) i = b i - (A *ᵥ x₀) i + 1 := by
      dsimp [a]
      field_simp [hpos.ne']
    linarith
  · exact mem_recessionCone_primal_feasible_region_of_mulVec_nonpos A b

/-- If a nonempty real matrix inequality region is the sum of a finite vertex
convex hull and a finite ray cone, its recession cone is that ray cone. -/
theorem polyhedron_recessionCone_eq_finitely_generated_cone
    {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (vertices : Fin p → Fin n → ℝ) (rays : Fin q → Fin n → ℝ)
    (h_nonempty : (primal_feasible_region A b).Nonempty)
    (h_repr : primal_feasible_region A b = convexHull ℝ (Set.range vertices) +
      (PointedCone.hull ℝ (Set.range rays) : Set (Fin n → ℝ))) :
    recessionCone ℝ (primal_feasible_region A b) =
      (PointedCone.hull ℝ (Set.range rays) : Set (Fin n → ℝ)) := by
  rw [h_repr]
  apply recessionCone_add_eq_of_isBounded_of_isClosed
  · exact isBounded_convexHull.mpr (Set.finite_range vertices).isBounded
  · obtain ⟨x, hx⟩ := h_nonempty
    rw [h_repr] at hx
    obtain ⟨y, hy, _, _, _⟩ := Set.mem_add.mp hx
    exact ⟨y, hy⟩
  · rw [Matrix.coe_columnCone_eq_hull_range rays]
    exact Matrix.isClosed_columnCone rays

/-- Row indices whose matrix evaluation is zero on every recession direction of the
primal feasible region. An implicit equality constrains feasible points, while membership
in this set concerns recession directions. -/
@[expose] def recessionFixedRows
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (Fin m) :=
  {i : Fin m |
    ∀ r : Fin n → ℝ, r ∈ recessionCone ℝ (primal_feasible_region A b) → (A *ᵥ r) i = 0}

/-- A row is recession-fixed exactly when its evaluation vanishes on every recession
direction of the primal feasible region. -/
theorem mem_recessionFixedRows_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {i : Fin m} :
    i ∈ recessionFixedRows A b ↔
      ∀ r : Fin n → ℝ, r ∈ recessionCone ℝ (primal_feasible_region A b) → (A *ᵥ r) i = 0 := by
  rfl

private lemma row_eq_zero_of_mem_recessionFixedRows
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {i : Fin m}
    (hi : i ∈ recessionFixedRows A b)
    {r : Fin n → ℝ}
    (hr : r ∈ recessionCone ℝ (primal_feasible_region A b)) :
    (A *ᵥ r) i = 0 := by
  exact (mem_recessionFixedRows_iff A b).1 hi r hr

private lemma exists_strict_drop_direction_of_not_mem_recessionFixedRows
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (h_nonempty : Set.Nonempty (primal_feasible_region A b))
    {i : Fin m}
    (hi : i ∉ recessionFixedRows A b) :
    ∃ r : Fin n → ℝ,
      r ∈ recessionCone ℝ (primal_feasible_region A b) ∧
      (A *ᵥ r) i < 0 := by
  have hi' :
      ¬ ∀ r : Fin n → ℝ, r ∈ recessionCone ℝ (primal_feasible_region A b) → (A *ᵥ r) i = 0 := by
    exact fun h ↦ hi ((mem_recessionFixedRows_iff A b).2 h)
  obtain ⟨r, hr, hr_ne⟩ :
      ∃ r ∈ recessionCone ℝ (primal_feasible_region A b), (A *ᵥ r) i ≠ 0 := by
    by_contra h
    apply hi'
    intro r hr
    by_contra hne
    exact h ⟨r, hr, hne⟩
  have hr_nonpos : A *ᵥ r ≤ 0 := by
    rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b h_nonempty] at hr
    exact hr
  exact ⟨r, hr, lt_of_le_of_ne (hr_nonpos i) hr_ne⟩

private lemma exists_common_drop_direction
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (h_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    ∃ d : Fin n → ℝ,
      (∀ j : Fin m, (A *ᵥ d) j ≤ 0) ∧
      (∀ j : Fin m, j ∈ recessionFixedRows A b → (A *ᵥ d) j = 0) ∧
      (∀ j : Fin m, j ∉ recessionFixedRows A b → (A *ᵥ d) j < 0) := by
  classical
  let I : Finset (Fin m) := Finset.univ.filter (fun i ↦ i ∉ recessionFixedRows A b)
  have hzero : (primal_feasible_region A (0 : Fin m → ℝ)).Nonempty := by
    refine ⟨0, (mem_primal_feasible_region_iff A 0 0).2 ?_⟩
    simp
  have hstrict :
      ∀ i ∈ I, ∃ r ∈ primal_feasible_region A (0 : Fin m → ℝ), (A *ᵥ r) i < 0 := by
    intro i hi
    have hi' : i ∉ recessionFixedRows A b := (Finset.mem_filter.mp hi).2
    obtain ⟨r, hr, hr_lt⟩ :=
      exists_strict_drop_direction_of_not_mem_recessionFixedRows A b h_nonempty hi'
    rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b h_nonempty] at hr
    exact ⟨r, hr, hr_lt⟩
  obtain ⟨d, hd, hd_strict⟩ :=
    exists_mem_polyhedron_le_set_strict_on_finset A 0 I hzero hstrict
  have hd_nonpos := (mem_primal_feasible_region_iff A 0 d).1 hd
  have hd_rec := mem_recessionCone_primal_feasible_region_of_mulVec_nonpos A b hd_nonpos
  refine ⟨d, fun j ↦ hd_nonpos j, ?_, ?_⟩
  · intro j hj
    exact row_eq_zero_of_mem_recessionFixedRows A b hj hd_rec
  · intro j hj
    exact hd_strict j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Adding the negative recession cone to a nonempty real matrix inequality region gives
the subsystem of inequalities on rows that vanish on every recession direction. -/
theorem primal_feasible_region_add_neg_recessionCone_eq_restricted_rows
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (h_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    primal_feasible_region A b + -recessionCone ℝ (primal_feasible_region A b) =
      {y : Fin n → ℝ |
        A.submatrix (Subtype.val : {i // i ∈ recessionFixedRows A b} → Fin m) id *ᵥ y ≤
          b ∘ (Subtype.val : {i // i ∈ recessionFixedRows A b} → Fin m)} := by
  ext y
  constructor
  · intro hy
    rcases Set.mem_add.mp hy with ⟨x, hx, r, hr, rfl⟩
    exact
      (Matrix.mulVec_le_iff_forall_mem A b (recessionFixedRows A b)
        (x + r)).2 <| by
      intro i hi
      have hneg_rec : -r ∈ recessionCone ℝ (primal_feasible_region A b) := by
        rwa [← mem_neg_recessionCone_iff]
      have hrow_zero_neg :
          (A *ᵥ (-r)) i = 0 :=
        row_eq_zero_of_mem_recessionFixedRows A b hi hneg_rec
      have hrow_zero : (A *ᵥ r) i = 0 := by
        simpa [Matrix.mulVec_neg] using congrArg Neg.neg hrow_zero_neg
      calc
        (A *ᵥ (x + r)) i
            = (A *ᵥ x) i + (A *ᵥ r) i := by
                rw [Matrix.mulVec_add]
                simp
        _ = (A *ᵥ x) i := by simp [hrow_zero]
        _ ≤ b i := hx i
  · intro hy
    have hy' :=
      (Matrix.mulVec_le_iff_forall_mem A b (recessionFixedRows A b) y).1 hy
    rcases exists_common_drop_direction A b h_nonempty with
      ⟨d, hd_nonpos, hd_zero, hd_strict⟩
    rcases
        exists_feasible_shift_of_common_drop_direction A b (recessionFixedRows A b)
          hy' hd_zero hd_strict with
      ⟨t, ht_nonneg, ht_feasible⟩
    have htd_nonpos : A *ᵥ (t • d) ≤ 0 := by
      intro i
      have hmul : t * (A *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg (hd_nonpos i)
      simpa [Matrix.mulVec_smul] using hmul
    have htd_rec : t • d ∈ recessionCone ℝ (primal_feasible_region A b) :=
      mem_recessionCone_primal_feasible_region_of_mulVec_nonpos A b htd_nonpos
    refine Set.mem_add.mpr ?_
    refine ⟨y + t • d, ht_feasible, -(t • d), ?_, ?_⟩
    · simpa using htd_rec
    · ext i
      simp

/-- A real matrix feasible region with positive affine dimension is nonempty. -/
lemma polyhedron_nonempty_of_pos_dim
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_dim : 0 < polyhedronDim (primal_feasible_region A b)) :
    (primal_feasible_region A b).Nonempty := by
  by_contra hP_empty
  have hP_dim_zero : polyhedronDim (primal_feasible_region A b) = 0 := by
    simp [polyhedronDim, Set.not_nonempty_iff_eq_empty.mp hP_empty]
  rw [hP_dim_zero] at hP_dim
  exact Nat.lt_irrefl 0 hP_dim

/-- If a real matrix feasible region is a polytope of positive affine dimension,
its recession dimension is strictly smaller than its affine dimension. -/
lemma recessionConeDim_lt_polyhedronDim_of_polytope_pos_dim
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_polytope : (primal_feasible_region A b).IsPolytope ℝ)
    (hP_dim : 0 < polyhedronDim (primal_feasible_region A b)) :
    recessionConeDim (primal_feasible_region A b) < polyhedronDim (primal_feasible_region A b) := by
  have hrec_zero := hP_polytope.isBounded.recessionCone_eq_singleton_zero
    (polyhedron_nonempty_of_pos_dim A b hP_dim)
  have hrec_dim_zero : recessionConeDim (primal_feasible_region A b) = 0 := by
    simp [recessionConeDim, hrec_zero]
  rwa [hrec_dim_zero]

/-- The strict dimension gap rules out the empty polyhedron. -/
lemma polyhedron_nonempty_of_dim_gt_dim_recession
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hdim : polyhedronDim (primal_feasible_region A b) > recessionConeDim (primal_feasible_region A b)) :
    (primal_feasible_region A b).Nonempty := by
  by_contra h_empty
  have hpoly_dim :
      polyhedronDim (primal_feasible_region A b) = 0 := by
    -- The affine span of the empty set has zero-dimensional direction.
    simp [polyhedronDim, Set.not_nonempty_iff_eq_empty.mp h_empty]
  have hrec_dim :
      recessionConeDim (primal_feasible_region A b) = n := by
    -- The recession cone of the empty set is all of `ℝ^n`.
    have hrec_univ : recessionCone ℝ (primal_feasible_region A b) = Set.univ := by
      ext r
      rw [mem_recessionCone_iff]
      simp [Set.not_nonempty_iff_eq_empty.mp h_empty]
    calc
      recessionConeDim (primal_feasible_region A b)
          = Module.finrank ℝ (Submodule.span ℝ (Set.univ : Set (Fin n → ℝ))) := by
              rw [recessionConeDim, hrec_univ]
      _ = Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) := by
            rw [Submodule.span_univ]
      _ = n := by
            simp
  rw [hpoly_dim, hrec_dim] at hdim
  exact (Nat.not_lt_zero n) hdim

/-- Every recession direction is a difference of two points in the
affine hull of the polyhedron. -/
lemma recessionCone_subset_affineSpan_direction
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty) :
    recessionCone ℝ (primal_feasible_region A b) ⊆
      (affineSpan ℝ (primal_feasible_region A b)).direction := by
  intro r hr
  obtain ⟨x₀, hx₀P⟩ := hP_nonempty
  have hx₀_aff :
      x₀ ∈ affineSpan ℝ (primal_feasible_region A b) :=
    mem_affineSpan ℝ hx₀P
  have hx₀rP :
      x₀ + r ∈ primal_feasible_region A b := by
    -- A recession direction keeps the chosen feasible base point feasible.
    rw [mem_recessionCone_iff] at hr
    simpa using hr hx₀P 1 zero_le_one
  have hx₀r_aff :
      x₀ + r ∈ affineSpan ℝ (primal_feasible_region A b) :=
    mem_affineSpan ℝ hx₀rP
  -- The direction vector is the difference of two points in the affine span.
  simpa using AffineSubspace.vsub_mem_direction hx₀r_aff hx₀_aff

/-- The recession span is a proper subspace of the affine-span
direction under the stated dimension gap. -/
lemma recession_cone_span_lt_affineSpan_direction
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hdim : polyhedronDim (primal_feasible_region A b) > recessionConeDim (primal_feasible_region A b)) :
    Submodule.span ℝ (recessionCone ℝ (primal_feasible_region A b)) <
      (affineSpan ℝ (primal_feasible_region A b)).direction := by
  have hP_nonempty :
      (primal_feasible_region A b).Nonempty :=
    polyhedron_nonempty_of_dim_gt_dim_recession A b hdim
  have hle :
      Submodule.span ℝ (recessionCone ℝ (primal_feasible_region A b)) ≤
        (affineSpan ℝ (primal_feasible_region A b)).direction := by
    -- Span membership reduces to the pointwise recession-direction inclusion.
    rw [Submodule.span_le]
    intro r hr
    exact recessionCone_subset_affineSpan_direction A b hP_nonempty hr
  have hfinrank_lt :
      Module.finrank ℝ (Submodule.span ℝ (recessionCone ℝ (primal_feasible_region A b))) <
        Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b)).direction := by
    simpa [polyhedronDim, recessionConeDim] using hdim
  have hne :
      Submodule.span ℝ (recessionCone ℝ (primal_feasible_region A b)) ≠
        (affineSpan ℝ (primal_feasible_region A b)).direction := by
    -- Equal finite-dimensional subspaces would have equal finrank.
    intro hEq
    rw [hEq] at hfinrank_lt
    exact lt_irrefl _ hfinrank_lt
  exact lt_of_le_of_ne hle hne

/-- The dimension gap yields a linear functional that vanishes on the
recession cone but is not constant on the polyhedron. -/
lemma exists_nonconstant_functional_vanishing_on_recession_cone
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hdim : polyhedronDim (primal_feasible_region A b) > recessionConeDim (primal_feasible_region A b)) :
    ∃ e : Fin n → ℝ,
      (∀ r ∈ recessionCone ℝ (primal_feasible_region A b), e ⬝ᵥ r = 0) ∧
      ¬ ∃ δ : ℝ, ∀ x ∈ primal_feasible_region A b, e ⬝ᵥ x = δ := by
  let P := primal_feasible_region A b
  let L : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (recessionCone ℝ P)
  let D : Submodule ℝ (Fin n → ℝ) := (affineSpan ℝ P).direction
  have hlt : L < D := by
    -- Convert the dimension gap into a strict subspace inclusion.
    simpa [L, D, P] using recession_cone_span_lt_affineSpan_direction A b hdim
  obtain ⟨v, hvD, hvL⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨φ, hφv, hLker⟩ := Submodule.exists_le_ker_of_notMem hvL
  let e : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm φ
  have he_apply (z : Fin n → ℝ) : e ⬝ᵥ z = φ z := by
    -- `dotProductEquiv` identifies linear forms with row vectors.
    have hphi : (dotProductEquiv ℝ (Fin n)) e = φ := by
      simp [e]
    simpa using congrArg (fun ψ => ψ z) hphi
  refine ⟨e, ?_, ?_⟩
  · intro r hr
    have hrL : r ∈ L := Submodule.subset_span hr
    have hrker : r ∈ LinearMap.ker φ := hLker hrL
    exact (he_apply r).trans (LinearMap.mem_ker.mp hrker)
  · rintro ⟨δ, hδ⟩
    have hker : D ≤ LinearMap.ker φ :=
      φ.affineSpan_direction_le_ker_of_eq_on (S := P) (b := δ)
        (fun {x} hx ↦ (he_apply x).symm.trans (hδ x hx))
    exact hφv (hker hvD)

open scoped Pointwise BigOperators Matrix

section

variable {n : ℕ}

/-- the recession cone of a nonempty polyhedron is polyhedral. -/
lemma recessionCone_isPolyhedral_of_polyhedron_nonempty
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty) :
    is_polyhedral_cone (recessionCone ℝ P) := by
  rcases hP_polyhedron with ⟨m, A, b, rfl⟩
  rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
  exact (is_polyhedral_cone_iff).2 ⟨m, A, rfl⟩

end

/-- For a polyhedron, natural-translate closure of one feasible base
point already forces a recession direction. -/
lemma mem_recessionCone_of_natTranslateMem
    {k m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ)
    (b : Fin m → ℝ)
    {x₀ r : Fin k → ℝ}
    (hx₀ : x₀ ∈ primal_feasible_region A b)
    (htranslate : ∀ t : ℕ, x₀ + (t : ℝ) • r ∈ primal_feasible_region A b) :
    r ∈ recessionCone ℝ (primal_feasible_region A b) := by
  have h_nonempty : Set.Nonempty (primal_feasible_region A b) := ⟨x₀, hx₀⟩
  change r ∈ recessionCone ℝ (primal_feasible_region A b)
  rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b h_nonempty]
  intro i
  by_contra hri
  have hri_pos : 0 < (A *ᵥ r) i := lt_of_not_ge hri
  obtain ⟨t, ht⟩ := exists_nat_gt ((b i - (A *ᵥ x₀) i + 1) / (A *ᵥ r) i)
  have hxt : x₀ + (t : ℝ) • r ∈ primal_feasible_region A b := htranslate t
  have hrow : (A *ᵥ x₀) i + (t : ℝ) * (A *ᵥ r) i ≤ b i := by
    simpa [primal_feasible_region, Matrix.mulVec_add, Matrix.mulVec_smul] using hxt i
  have hmul : b i - (A *ᵥ x₀) i + 1 < (t : ℝ) * (A *ᵥ r) i := by
    have ht' : ((b i - (A *ᵥ x₀) i + 1) / (A *ᵥ r) i) < (t : ℝ) := by
      exact_mod_cast ht
    exact (div_lt_iff₀ hri_pos).1 ht'
  linarith
