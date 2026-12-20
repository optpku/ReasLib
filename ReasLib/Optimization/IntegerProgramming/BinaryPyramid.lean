/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Notation
import ReasLib.LinearAlgebra.AffineIndependent
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A facet of the binary pyramid

The convex hull of `(1,1,0)`, `(1,0,0)`, `(0,1,0)`, `(1,0,1)`, and
`(0,1,1)` is three-dimensional. The inequality `x₁ + x₂ + x₃ ≤ 2` is
valid on the hull and exposes the face spanned by the three tight
vertices. Affine independence gives dimension two for this face and
hence proves it is a facet.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace BinaryPyramid

/-- The binary pyramid vertex `(1,1,0)`. -/
def v110 : Fin 3 → ℝ :=
  ![(1 : ℝ), 1, 0]

/-- The binary pyramid vertex `(1,0,0)`. -/
def v100 : Fin 3 → ℝ :=
  ![(1 : ℝ), 0, 0]

/-- The binary pyramid vertex `(0,1,0)`. -/
def v010 : Fin 3 → ℝ :=
  ![(0 : ℝ), 1, 0]

/-- The binary pyramid vertex `(1,0,1)`. -/
def v101 : Fin 3 → ℝ :=
  ![(1 : ℝ), 0, 1]

/-- The binary pyramid vertex `(0,1,1)`. -/
def v011 : Fin 3 → ℝ :=
  ![(0 : ℝ), 1, 1]

/-- The concrete binary set
`S = {(1,1,0), (1,0,0), (0,1,0), (1,0,1), (0,1,1)} ⊆ {0,1}^3`
of pyramid vertices, with zero-based coordinates on `Fin 3`. -/
def vertices : Set (Fin 3 → ℝ) :=
  { v110,
    v100,
    v010,
    v101,
    v011 }

/-- The vertex set consists of exactly the five specified binary points. -/
theorem mem_vertices_iff
    (x : Fin 3 → ℝ) :
    x ∈ vertices ↔
      x = v110 ∨
        x = v100 ∨
        x = v010 ∨
        x = v101 ∨
        x = v011 := by
  simp [vertices]

/-- The convex hull of the five binary pyramid vertices. -/
def polytope : Set (Fin 3 → ℝ) :=
  convexHull ℝ vertices

/-- The lifted coefficient vector `(1,1,1)` defining the lifted inequality `x₁ + x₂ + x₃ ≤ 2`.
-/
def liftedCoeffs : Fin 3 → ℝ :=
  ![(1 : ℝ), 1, 1]

/-- The lifted coefficient vector is exactly `(1,1,1)`. -/
theorem liftedCoeffs_eq :
    liftedCoeffs = ![(1 : ℝ), 1, 1] := rfl

/-- The face of `conv(S)` cut out by the lifted inequality `x₁ + x₂ + x₃ ≤ 2`. -/
def liftedFace : Set (Fin 3 → ℝ) :=
  {x | x ∈ polytope ∧ liftedCoeffs ⬝ᵥ x = 2}

/-- Membership in `liftedFace` means belonging to `conv(S)` and meeting the lifted
inequality at equality. -/
theorem mem_liftedFace_iff
    (x : Fin 3 → ℝ) :
    x ∈ liftedFace ↔
      x ∈ polytope ∧ liftedCoeffs ⬝ᵥ x = 2 := Iff.rfl

/-- Every listed vertex belongs to the polytope `conv(S)`. -/
theorem mem_polytope_of_mem_vertices
    {x : Fin 3 → ℝ}
    (hx : x ∈ vertices) :
    x ∈ polytope := by
  -- The example vertices are exactly the generators of the defining convex hull.
  exact subset_convexHull ℝ vertices hx

/-- The lifted inequality `x₁ + x₂ + x₃ ≤ 2` is valid throughout the polytope. -/
theorem lifted_inequality_valid :
    ∀ ⦃x : Fin 3 → ℝ⦄, x ∈ polytope →
      liftedCoeffs ⬝ᵥ x ≤ 2 := by
  let halfspace : Set (Fin 3 → ℝ) := {x | liftedCoeffs ⬝ᵥ x ≤ 2}
  have hvertices : vertices ⊆ halfspace := by
    -- Each vertex satisfies the lifted inequality by direct evaluation.
    intro x hx
    rcases (mem_vertices_iff x).1 hx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [halfspace, liftedCoeffs_eq, v110, v100, v010, v101, v011,
        dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have hconvex : Convex ℝ halfspace := by
    -- The halfspace is the preimage of `(-∞, 2]` under the dot-product map.
    simpa [halfspace, dotProductBilin_apply_apply] using
      convex_halfSpace_le (dotProductBilin ℝ ℝ liftedCoeffs).isLinear (2 : ℝ)
  -- Validity extends from the vertices to their convex hull.
  exact convexHull_min hvertices hconvex

/-- A listed vertex belongs to the lifted face once it is tight for the
lifted inequality. -/
private theorem mem_liftedFace_of_mem_vertices_of_tight
    {x : Fin 3 → ℝ}
    (hx : x ∈ vertices)
    (htight : liftedCoeffs ⬝ᵥ x = 2) :
    x ∈ liftedFace := by
  refine (mem_liftedFace_iff x).2 ?_
  exact ⟨mem_polytope_of_mem_vertices hx, htight⟩

/-- The lifted face is the exposed subset cut out by maximizing
`x ↦ x₁ + x₂ + x₃` on `conv(S)`. -/
theorem isExposed_liftedFace :
    IsExposed ℝ polytope liftedFace := by
  have hvalid : ∀ ⦃x : Fin 3 → ℝ⦄, x ∈ polytope →
      dotProductBilin ℝ ℝ liftedCoeffs x ≤ 2 := by
    simpa only [dotProductBilin_apply_apply] using lifted_inequality_valid
  have hv110 : v110 ∈ polytope :=
    mem_polytope_of_mem_vertices (by simp [vertices])
  have htight : dotProductBilin ℝ ℝ liftedCoeffs v110 = 2 := by
    norm_num [dotProductBilin_apply_apply, liftedCoeffs_eq, v110, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have hface : liftedFace =
      {x | x ∈ polytope ∧ dotProductBilin ℝ ℝ liftedCoeffs x = 2} := by
    simp only [liftedFace, dotProductBilin_apply_apply]
  rw [hface, LinearMap.eq_set_eq_toExposed_of_mem hvalid hv110 htight]
  exact ContinuousLinearMap.toExposed.isExposed

/-- The four vertices `(1,0,0)`, `(1,1,0)`, `(1,0,1)`, and `(0,1,0)`
are affinely independent in `ℝ^3`. -/
theorem affineIndependent_polytopeFamily :
    AffineIndependent ℝ
      ![v100, v110, v101, v010] := by
  rw [affineIndependent_iff_linearIndependent_tail_sub]
  let e1 : Fin 3 → ℝ := Pi.single 1 1
  let e2 : Fin 3 → ℝ := Pi.single 2 1
  let v : Fin 3 → ℝ := -Pi.single 0 1 + Pi.single 1 1
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h22 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
  have htail :
      (fun i : Fin 3 ↦
        ![v100, v110, v101, v010] i.succ -
          ![v100, v110, v101, v010] 0) =
        ![e1, e2, v] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [e1, e2, v, v100, v110, v101, v010, Pi.single_apply,
        Matrix.cons_val_zero', Matrix.cons_val_two, h02, h12, h22]
  rw [htail]
  have hpair : LinearIndependent ℝ ![e2, v] := by
    have he2_ne : e2 ≠ 0 := by
      intro hzero
      have hcoord := congrArg (fun x : Fin 3 → ℝ ↦ x 2) hzero
      norm_num [e2] at hcoord
    apply (LinearIndependent.pair_iff' he2_ne).2
    intro a ha
    have hcoord := congrArg (fun x : Fin 3 → ℝ ↦ x 0) ha
    norm_num [e2, v, Pi.single_apply, h02] at hcoord
  have he1_not_mem : e1 ∉ Submodule.span ℝ (Set.range ![e2, v]) := by
    intro he1_mem
    have he1_mem' : e1 ∈ Submodule.span ℝ ({v, e2} : Set (Fin 3 → ℝ)) := by
      simpa [Matrix.range_cons_cons_empty, Set.pair_comm] using he1_mem
    rcases (Submodule.mem_span_pair).1 he1_mem' with ⟨a, b, hab⟩
    have hcoord0 := congrArg (fun x : Fin 3 → ℝ ↦ x 0) hab
    have hcoord1 := congrArg (fun x : Fin 3 → ℝ ↦ x 1) hab
    norm_num [e1, e2, v, Pi.single_apply, h02, h12] at hcoord0 hcoord1
    linarith
  exact hpair.finCons he1_not_mem

/-- The three tight vertices `(1,1,0)`, `(1,0,1)`, and `(0,1,1)` are
affinely independent. -/
theorem affineIndependent_liftedFaceFamily :
    AffineIndependent ℝ
      ![v110, v101, v011] := by
  rw [affineIndependent_iff_linearIndependent_tail_sub]
  let v1 : Fin 3 → ℝ := ![(0 : ℝ), -1, 1]
  let v2 : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]
  have htail :
      (fun i : Fin 2 ↦
        ![v110, v101, v011] i.succ -
          ![v110, v101, v011] 0) =
        ![v1, v2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [v1, v2, v110, v101, v011, Matrix.cons_val_zero', Matrix.cons_val_two]
  rw [htail]
  have hv1_ne : v1 ≠ 0 := by
    intro hv1_zero
    have hcoord := congrArg (fun x : Fin 3 → ℝ ↦ x 2) hv1_zero
    norm_num [v1, Matrix.cons_val_two] at hcoord
  apply (LinearIndependent.pair_iff' hv1_ne).2
  intro a ha
  have hcoord := congrArg (fun x : Fin 3 → ℝ ↦ x 0) ha
  -- The first coordinate rules out every scalar multiple.
  norm_num [v1, v2] at hcoord

/-- A set containing four affinely independent points in `ℝ^3` spans the ambient
affine space. -/
private theorem affineSpan_eq_top_of_affineIndependentFamily
    {P : Set (Fin 3 → ℝ)} {p : Fin 4 → Fin 3 → ℝ}
    (hp : AffineIndependent ℝ p)
    (hp_range : Set.range p ⊆ P) :
    affineSpan ℝ P = ⊤ := by
  have hp_top : affineSpan ℝ (Set.range p) = ⊤ := by
    -- A `Fin 4`-indexed affinely independent family in `ℝ^3` has maximal affine span.
    exact
      (hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).2
        (by simp [Module.finrank_fintype_fun_eq_card])
  apply top_unique
  have hle : affineSpan ℝ (Set.range p) ≤ affineSpan ℝ P :=
    affineSpan_mono ℝ hp_range
  simpa [hp_top] using hle

/-- The ambient polytope has affine dimension `3`. -/
theorem finrank_direction_affineSpan_polytope :
    Module.finrank ℝ (affineSpan ℝ polytope).direction = 3 := by
  let p : Fin 4 → Fin 3 → ℝ :=
    ![v100, v110, v101, v010]
  have hp_affineIndependent : AffineIndependent ℝ p := by
    simpa [p] using affineIndependent_polytopeFamily
  have hp_range : Set.range p ⊆ polytope := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    fin_cases i
    · exact mem_polytope_of_mem_vertices (x := v100) (by simp [vertices])
    · exact mem_polytope_of_mem_vertices (x := v110) (by simp [vertices])
    · exact mem_polytope_of_mem_vertices (x := v101) (by simp [vertices])
    · exact mem_polytope_of_mem_vertices (x := v010) (by simp [vertices])
  have htop : affineSpan ℝ polytope = ⊤ :=
    affineSpan_eq_top_of_affineIndependentFamily hp_affineIndependent hp_range
  rw [htop, AffineSubspace.direction_top, finrank_top]
  simp [Module.finrank_fintype_fun_eq_card]

/-- The dot-product map is the sum of coordinate projections scaled by their coefficients. -/
private theorem dotProductBilin_eq_sum_proj (c : Fin 3 → ℝ) :
    dotProductBilin ℝ ℝ c = ∑ i, c i • LinearMap.proj i := by
  ext x
  simp [dotProductBilin_apply_apply, dotProduct]

/-- The linear functional with coefficient vector `(1,1,1)` is nonzero. -/
private theorem liftedLinearMap_ne_zero :
    dotProductBilin ℝ ℝ liftedCoeffs ≠ 0 := by
  intro hzero
  have hvalue := congrArg (fun L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ ↦ L (Pi.single 0 1)) hzero
  norm_num [dotProductBilin_apply_apply, liftedCoeffs_eq, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_two, Pi.single_apply] at hvalue

/-- Every direction of the lifted equality face lies in the kernel of its dot-product map. -/
private theorem liftedFace_direction_le_ker :
    (affineSpan ℝ liftedFace).direction ≤ LinearMap.ker (dotProductBilin ℝ ℝ liftedCoeffs) := by
  -- The dot-product map is constant on the equality face.
  apply LinearMap.affineSpan_direction_le_ker_of_eq_on (b := 2)
  intro x hx
  simpa only [dotProductBilin_apply_apply] using ((mem_liftedFace_iff x).1 hx).2

/-- The lifted equality face has affine dimension `2`. -/
theorem finrank_direction_affineSpan_liftedFace :
    Module.finrank ℝ (affineSpan ℝ liftedFace).direction = 2 := by
  let p : Fin 3 → Fin 3 → ℝ :=
    ![v110, v101, v011]
  have hp_affineIndependent : AffineIndependent ℝ p := by
    simpa [p] using affineIndependent_liftedFaceFamily
  have hp_range : Set.range p ⊆ liftedFace := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    fin_cases i
    · have htight : liftedCoeffs ⬝ᵥ v110 = 2 := by
        norm_num [liftedCoeffs_eq, v110, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
      exact mem_liftedFace_of_mem_vertices_of_tight (x := v110)
        (by simp [vertices]) htight
    · have htight : liftedCoeffs ⬝ᵥ v101 = 2 := by
        norm_num [liftedCoeffs_eq, v101, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
      exact mem_liftedFace_of_mem_vertices_of_tight (x := v101)
        (by simp [vertices]) htight
    · have htight : liftedCoeffs ⬝ᵥ v011 = 2 := by
        norm_num [liftedCoeffs_eq, v011, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
      exact mem_liftedFace_of_mem_vertices_of_tight (x := v011)
        (by simp [vertices]) htight
  have hspan_le : affineSpan ℝ (Set.range p) ≤ affineSpan ℝ liftedFace :=
    affineSpan_mono ℝ hp_range
  have hp_dim :
      Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction = 2 := by
    rw [direction_affineSpan]
    have hcard :
        Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 = 3 := by
      simpa using
        (AffineIndependent.finrank_vectorSpan_add_one (k := ℝ) (p := p) hp_affineIndependent)
    omega
  have hface_dim_lower :
      2 ≤ Module.finrank ℝ (affineSpan ℝ liftedFace).direction := by
    simpa [hp_dim] using
      Submodule.finrank_mono (AffineSubspace.direction_le hspan_le)
  have hker_dim :
      Module.finrank ℝ (LinearMap.ker (dotProductBilin ℝ ℝ liftedCoeffs)) = 2 := by
    have hker_add_one :
        Module.finrank ℝ (LinearMap.ker (dotProductBilin ℝ ℝ liftedCoeffs)) + 1 =
          3 := by
      let f : Module.Dual ℝ (Fin 3 → ℝ) := dotProductBilin ℝ ℝ liftedCoeffs
      have hf : f ≠ 0 := by
        simpa [f] using liftedLinearMap_ne_zero
      simpa [f, Module.finrank_fintype_fun_eq_card] using f.finrank_ker_add_one_of_ne_zero hf
    omega
  have hface_dim_upper :
      Module.finrank ℝ (affineSpan ℝ liftedFace).direction ≤ 2 := by
    simpa [hker_dim] using
      Submodule.finrank_mono liftedFace_direction_le_ker
  exact le_antisymm hface_dim_upper hface_dim_lower

/-- The level-2 equality face of the inequality `x₁ + x₂ + x₃ ≤ 2` is a facet of the
convex hull of the five binary pyramid vertices. -/
theorem isFacetOf_liftedFace :
    IsFacetOf polytope liftedFace := by
  have hp0_tight : liftedCoeffs ⬝ᵥ v110 = 2 := by
    norm_num [liftedCoeffs_eq, v110, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have hp0 : v110 ∈ liftedFace := by
    -- The vertex `(1,1,0)` is tight for the lifted inequality.
    exact mem_liftedFace_of_mem_vertices_of_tight
      (by simp [vertices]) hp0_tight
  rw [isFacetOf_iff]
  refine ⟨⟨v110, hp0⟩, isExposed_liftedFace, ?_⟩
  -- The explicit affine-dimension computations give the codimension-one relation.
  calc
    Module.finrank ℝ (affineSpan ℝ liftedFace).direction + 1
        = 2 + 1 := by rw [finrank_direction_affineSpan_liftedFace]
    _ = 3 := by norm_num
    _ = Module.finrank ℝ (affineSpan ℝ polytope).direction := by
      rw [finrank_direction_affineSpan_polytope]

end BinaryPyramid
