/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! # Separating families on tensor products -/

public section

/-- Over a principal ideal domain R, with V torsion-free: if linear forms f_i on U have common
kernel 0, so do the maps f_i ⊗ 1 : U ⊗ V → V. -/
theorem TensorProduct.eq_zero_of_separating {U V} [AddCommGroup U] [AddCommGroup V] {R ι} [CommRing R]
  [IsDomain R] [IsPrincipalIdealRing R] [Module R U] [Module R V] [Module.IsTorsionFree R V]
  {f : ι → Module.Dual R U} (hf : ∀ {a}, (∀ i, f i a = 0) → a = 0) Z
  (h : ∀ i, TensorProduct.lift (.lsmul R V ∘ₗ f i) Z = 0) : Z = 0 := by
  obtain ⟨S, _, W, rfl⟩ := by simpa using
    TensorProduct.exists_finite_submodule_right_of_setFinite {Z}
  obtain ⟨b, rfl⟩ := W.eq_repr_basis_right (Module.finBasis ..)
  simp [b.ext (g := 0) (hf fun i ↦ (Module.finBasis ..).linearIndependent.eq_coords_of_eq (g := 0)
    (Subtype.ext (by simpa [b.sum_fintype] using h i)) ·)]

end
