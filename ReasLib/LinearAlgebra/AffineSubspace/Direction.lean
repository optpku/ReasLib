module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped Pointwise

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
