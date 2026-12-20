/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Ziyu Wang, Wanli Ma, Yunxi Duan, Suwan Wu, Siyuan Shao
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Directions of affine subspaces

A nonempty affine subspace is the translate of its direction through any of its points, and
its direction consists of the pairwise differences of its points. A linear map that is
constant on a set kills the direction of its affine span. For a nonempty solution set of a
matrix equation the direction is exactly the kernel of the matrix, and quotienting an affine
subspace by its direction sends the subspace to a single point.

The module also relates the dimension of an affine span to linear equivalences, inclusion of
affine subspaces, and the singleton case. Taking a nonzero step along a line preserves the
affine span of the two points, and taking a positive step in every direction forces the
affine span to be the whole space.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Chapter 1.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Chapters 2–4.
* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 6, 11, and 13.
-/

open scoped Pointwise Matrix

namespace AffineSubspace

universe u

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- The carrier of the direction of a nonempty affine subspace of a real vector space
is the set of pairwise differences of its points. Translating that direction through
any point of the affine subspace recovers its carrier. -/
public theorem direction_eq_vsub_set_and_translate
    (C : AffineSubspace ℝ X) (hC : (C : Set X).Nonempty) :
    (C.direction : Set X) = (C : Set X) -ᵥ (C : Set X) ∧
    ∀ ⦃x : X⦄, x ∈ C → (C : Set X) = (fun v ↦ v +ᵥ x) '' (C.direction : Set X) := by
  refine ⟨coe_direction_eq_vsub_set hC, ?_⟩
  intro x hx
  ext y
  constructor
  · intro hy
    exact ⟨y -ᵥ x, vsub_mem_direction hy hx, vsub_vadd y x⟩
  · rintro ⟨v, hv, rfl⟩
    exact vadd_mem_of_mem_direction hv hx

end AffineSubspace

universe u

/-- A continuous linear equivalence between finite-dimensional real normed spaces preserves
the dimension of the direction of the affine span of any set. -/
public theorem finrank_direction_affineSpan_image_continuousLinearEquiv
    {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F)
    (S : Set E) :
    Module.finrank ℝ (affineSpan ℝ (e '' S)).direction =
      Module.finrank ℝ (affineSpan ℝ S).direction := by
  let f : E →ᵃ[ℝ] F := e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hmap :
      affineSpan ℝ (e '' S) = (affineSpan ℝ S).map f := by
    symm
    simpa [f] using (AffineSubspace.map_span f S)
  rw [hmap, AffineSubspace.map_direction]
  have hf : f.linear = e.toLinearEquiv.toLinearMap := rfl
  rw [hf]
  exact LinearEquiv.finrank_map_eq e.toLinearEquiv (affineSpan ℝ S).direction

/-- If a linear map is constant on a set, the direction of its affine span lies in the map's
kernel. -/
public theorem LinearMap.affineSpan_direction_le_ker_of_eq_on
    {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (L : V →ₗ[k] W) {S : Set V} {b : W} (h : ∀ ⦃x⦄, x ∈ S → L x = b) :
    (affineSpan k S).direction ≤ LinearMap.ker L := by
  rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
  intro v hv
  rcases Set.mem_vsub.mp hv with ⟨x, hx, y, hy, rfl⟩
  exact LinearMap.mem_ker.mpr (by rw [vsub_eq_sub, map_sub, h hx, h hy, sub_self])

/-- A nonempty affine subspace included in another affine subspace with the same
finite-dimensional direction rank equals that subspace. -/
public theorem AffineSubspace.eq_of_le_of_finrank_direction_eq
    {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]
    {A B : AffineSubspace k P} [FiniteDimensional k B.direction]
    (hA : (A : Set P).Nonempty) (hle : A ≤ B)
    (hrank : Module.finrank k A.direction = Module.finrank k B.direction) : A = B :=
  AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) hrank) hA hle

/-- If `xtilde` is a nonzero scalar step from `xbar` toward `xhat`, then `xhat` belongs
to the affine span of `xbar` and `xtilde`. -/
public theorem AffineSubspace.mem_affineSpan_pair_of_nonzero_step
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (xbar xtilde xhat : V) {ε : k}
    (hxtilde : xtilde = xbar + ε • (xhat - xbar)) (hε : ε ≠ 0) :
    xhat ∈ affineSpan k ({xbar, xtilde} : Set V) := by
  have hline : ε⁻¹ • (xtilde - xbar) + xbar = xhat := by
    rw [hxtilde, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε, one_smul,
      sub_add_cancel]
  rw [← hline]
  simpa only [vsub_eq_sub, vadd_eq_add] using
    smul_vsub_vadd_mem_affineSpan_pair (ε⁻¹) xbar xtilde

/-- If every direction from a point admits a positive step into a set, the set spans
the entire real vector space affinely. -/
public theorem affineSpan_eq_top_of_forall_exists_pos_add_smul_mem
    {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {z : E}
    (h : ∀ y : E, ∃ ε : ℝ, 0 < ε ∧ z + ε • y ∈ C) :
    affineSpan ℝ C = ⊤ := by
  obtain ⟨ε, _, hz⟩ := h 0
  have hzC : z ∈ C := by simpa using hz
  apply top_unique
  intro p _
  obtain ⟨t, ht, hw⟩ := h (p - z)
  have hw' : AffineMap.lineMap z p t ∈ C := by
    simpa [AffineMap.lineMap_apply_module', add_comm] using hw
  have hp := AffineMap.lineMap_mem t⁻¹
    (subset_affineSpan ℝ C hzC) (subset_affineSpan ℝ C hw')
  simpa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht.ne'] using hp

/-- If the affine hull of `P` is the solution set of `Aeq *ᵥ x = beq` and `P` contains `x0`,
then the direction of the affine hull is the kernel of `Aeq.mulVecLin`. -/
public lemma affine_hull_direction_eq_matrix_kernel_of_eq_system
    {n meq : ℕ}
    (P : Set (Fin n → ℝ))
    (Aeq : Matrix (Fin meq) (Fin n) ℝ)
    (beq : Fin meq → ℝ)
    (x0 : Fin n → ℝ)
    (hx0 : x0 ∈ P)
    (hAff : (affineSpan ℝ P : Set (Fin n → ℝ)) = {x : Fin n → ℝ | Aeq *ᵥ x = beq}) :
    (affineSpan ℝ P).direction = LinearMap.ker Aeq.mulVecLin := by
  have hx0_aff : x0 ∈ affineSpan ℝ P := subset_affineSpan ℝ P hx0
  have hx0_eq : Aeq *ᵥ x0 = beq := by
    change x0 ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) at hx0_aff
    have hx0_eq_set :
        x0 ∈ ({x : Fin n → ℝ | Aeq *ᵥ x = beq} : Set (Fin n → ℝ)) := by
      rwa [hAff] at hx0_aff
    exact hx0_eq_set
  have hSet :
      {x : Fin n → ℝ | Aeq *ᵥ x = beq} =
        (AffineSubspace.mk' x0 Aeq.mulVecLin.ker : Set (Fin n → ℝ)) := by
    ext x
    -- Rewrite the affine solution set as a translate of the matrix kernel through one solution.
    change Aeq *ᵥ x = beq ↔ x ∈ AffineSubspace.mk' x0 Aeq.mulVecLin.ker
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVec_sub, hx0_eq, sub_eq_zero]
  have hAffSubspace :
      affineSpan ℝ P = AffineSubspace.mk' x0 Aeq.mulVecLin.ker := by
    ext x
    change
      (x ∈ (affineSpan ℝ P : Set (Fin n → ℝ))) ↔
        x ∈ (AffineSubspace.mk' x0 Aeq.mulVecLin.ker : Set (Fin n → ℝ))
    rw [hAff, hSet]
  -- The direction of a point-translate is the underlying kernel submodule.
  rw [hAffSubspace, AffineSubspace.direction_mk']

/-- The quotient by the direction of an affine subspace sends it to the singleton at
the image of any point `m0` of the subspace. -/
public theorem AffineSubspace.image_direction_mkQ_eq_singleton
    {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (M : AffineSubspace R V)
    {m0 : V} (hm0 : m0 ∈ M) :
    (M.direction.mkQ '' (M : Set V)) = {M.direction.mkQ m0} := by
  classical
  ext q
  constructor
  · rintro ⟨m, hmM, rfl⟩
    have hsub : m - m0 ∈ M.direction := by
      simpa [vsub_eq_sub] using (AffineSubspace.vsub_mem_direction hmM hm0)
    have hEq :
        (Submodule.Quotient.mk m : V ⧸ M.direction) = Submodule.Quotient.mk m0 :=
      (Submodule.Quotient.eq (p := M.direction)).2 hsub
    have : M.direction.mkQ m = M.direction.mkQ m0 := by
      simpa [Submodule.mkQ_apply] using hEq
    simp [this]
  · intro hq
    have : q = M.direction.mkQ m0 := by simpa using hq
    subst this
    exact ⟨m0, hm0, rfl⟩

/-- Disjointness forces the distinguished quotient point `mkQ m0` (with `m0 ∈ M`) to lie outside
`mkQ '' C`. -/
public theorem quotient_point_not_mem_image_of_disjoint {n : Nat} {C : Set (Fin n → ℝ)}
    (M : AffineSubspace ℝ (Fin n → ℝ)) {m0 : Fin n → ℝ} (hm0 : m0 ∈ M)
    (hCM : Disjoint C (M : Set (Fin n → ℝ))) :
    M.direction.mkQ m0 ∉ (M.direction.mkQ '' C) := by
  classical
  intro hmem
  rcases hmem with ⟨c, hcC, hcEq⟩
  have hsub : c - m0 ∈ M.direction := by
    have hcEq' :
        (Submodule.Quotient.mk c : (Fin n → ℝ) ⧸ M.direction) = Submodule.Quotient.mk m0 := by
      simpa [Submodule.mkQ_apply] using hcEq
    exact (Submodule.Quotient.eq (p := M.direction)).1 hcEq'
  have hcM : c ∈ M := by
    -- membership in an affine subspace is characterized by `vsub` membership in the direction
    have : c -ᵥ m0 ∈ M.direction := by simpa [vsub_eq_sub] using hsub
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hm0 c).1 this
  exact (Set.disjoint_left.1 hCM) hcC hcM

/-- A nonempty subset of `Fin n → ℝ` is a singleton if the direction of its affine span
has finrank zero. -/
public lemma exists_eq_singleton_of_nonempty_finrank_direction_affineSpan_eq_zero
    {n : ℕ}
    {s : Set (Fin n → ℝ)}
    (hs_nonempty : s.Nonempty)
    (hs_dim : Module.finrank ℝ (affineSpan ℝ s).direction = 0) :
    ∃ x, s = ({x} : Set (Fin n → ℝ)) := by
  obtain ⟨x0, hx0s⟩ := hs_nonempty
  -- The zero direction identifies the affine span with the singleton span through `x0`.
  have hdir : (affineSpan ℝ s).direction = ⊥ := by
    exact Submodule.finrank_eq_zero.mp hs_dim
  have hspan_eq : affineSpan ℝ s = affineSpan ℝ ({x0} : Set (Fin n → ℝ)) := by
    refine
      (AffineSubspace.eq_iff_direction_eq_of_mem
        (mem_affineSpan ℝ hx0s)
        (mem_affineSpan ℝ (Set.mem_singleton x0))).2 ?_
    simpa [direction_affineSpan, vectorSpan_singleton] using hdir
  refine ⟨x0, ?_⟩
  ext x
  constructor
  · intro hx
    -- Every point of `s` lies in the singleton affine span, hence equals the base point.
    have hx_span : x ∈ affineSpan ℝ s := mem_affineSpan ℝ hx
    rw [hspan_eq, AffineSubspace.mem_affineSpan_singleton] at hx_span
    simpa [Set.mem_singleton_iff] using hx_span
  · intro hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hx0s

/-- If a subset of a module contains zero, its affine span and its linear span have
the same carrier. -/
public theorem affineSpan_eq_span_of_zero_mem_set
    {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {s : Set E} (hzero : 0 ∈ s) :
    (affineSpan 𝕜 s : Set E) = Submodule.span 𝕜 s := by
  exact congrArg (fun A : AffineSubspace 𝕜 E => (A : Set E))
    (affineSpan_eq_span_of_zero_mem (mem_affineSpan 𝕜 hzero))

/-- If a linear functional vanishes on the direction of an affine subspace, then it is constant
on that affine subspace. -/
public lemma affineSubspace_subset_setOf_apply_eq_of_le_ker_direction
    {V : Type*} [AddCommGroup V] [Module ℝ V] (A : AffineSubspace ℝ V) {x0 : V} (hx0 : x0 ∈ A)
    (f : Module.Dual ℝ V) (hdir : A.direction ≤ LinearMap.ker f) :
    (A : Set V) ⊆ {x : V | f x = f x0} := by
  intro x hx
  have hv : x -ᵥ x0 ∈ A.direction := A.vsub_mem_direction hx hx0
  have hker : x -ᵥ x0 ∈ LinearMap.ker f := hdir hv
  have hsub : f (x -ᵥ x0) = 0 := by
    simpa [LinearMap.mem_ker] using hker
  have : f x - f x0 = 0 := by
    simpa [vsub_eq_sub, map_sub] using hsub
  exact sub_eq_zero.mp this
