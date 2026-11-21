module

public import Mathlib.Data.Finite.Defs
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Algebra.Group.End

universe u v

noncomputable section

public section

variable {F : Type u} [Group F] {X : Type v}

namespace FreeGroupBasis

/-- The `(T1)` inversion automorphism relative to `basis`. -/
private def invertElementaryNielsenEndomorphism
    (basis : FreeGroupBasis X F) (x : X) : F →* F :=
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  basis.lift fun z ↦ if z = x then (basis x)⁻¹ else basis z

@[simp] private theorem invertElementaryNielsenEndomorphism_apply_self
    (basis : FreeGroupBasis X F) (x : X) :
    invertElementaryNielsenEndomorphism basis x (basis x) = (basis x)⁻¹ := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [invertElementaryNielsenEndomorphism]

@[simp] private theorem invertElementaryNielsenEndomorphism_apply_of_ne
    (basis : FreeGroupBasis X F) {x z : X} (hz : z ≠ x) :
    invertElementaryNielsenEndomorphism basis x (basis z) = basis z := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [invertElementaryNielsenEndomorphism, hz]

/-- The `(T1)` inversion automorphism relative to `basis`. -/
def elementaryNielsenInversion
    (basis : FreeGroupBasis X F) (x : X) : MulAut F :=
  MonoidHom.toMulEquiv
    (invertElementaryNielsenEndomorphism basis x)
    (invertElementaryNielsenEndomorphism basis x)
    (by
      apply basis.ext_hom
      intro z
      by_cases hz : z = x
      · subst hz
        simp
      · simp [MonoidHom.comp_apply, hz])
    (by
      apply basis.ext_hom
      intro z
      by_cases hz : z = x
      · subst hz
        simp
      · simp [MonoidHom.comp_apply, hz])

/-- The inversion automorphism sends the chosen basis element `basis x` to its inverse. -/
@[simp] theorem elementaryNielsenInversion_apply_self
    (basis : FreeGroupBasis X F) (x : X) :
    elementaryNielsenInversion basis x (basis x) = (basis x)⁻¹ := by
  simp [elementaryNielsenInversion]

/-- The inversion automorphism fixes every basis element other than `basis x`. -/
@[simp] theorem elementaryNielsenInversion_apply_of_ne
    (basis : FreeGroupBasis X F) {x z : X} (hz : z ≠ x) :
    elementaryNielsenInversion basis x (basis z) = basis z := by
  simp [elementaryNielsenInversion, hz]

/-- The `(T2)` transvection endomorphism relative to `basis`. -/
private def multiplyElementaryNielsenEndomorphism
    (basis : FreeGroupBasis X F) (x y : X) : F →* F :=
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  basis.lift fun z ↦ if z = x then basis x * basis y else basis z

/-- The inverse endomorphism for the `(T2)` transvection relative to `basis`. -/
private def multiplyElementaryNielsenEndomorphismInv
    (basis : FreeGroupBasis X F) (x y : X) : F →* F :=
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  basis.lift fun z ↦ if z = x then basis x * (basis y)⁻¹ else basis z

@[simp] private theorem multiplyElementaryNielsenEndomorphism_apply_fst
    (basis : FreeGroupBasis X F) (x y : X) :
    multiplyElementaryNielsenEndomorphism basis x y (basis x) = basis x * basis y := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [multiplyElementaryNielsenEndomorphism]

@[simp] private theorem multiplyElementaryNielsenEndomorphism_apply_of_ne
    (basis : FreeGroupBasis X F) (x y : X) {z : X} (hz : z ≠ x) :
    multiplyElementaryNielsenEndomorphism basis x y (basis z) = basis z := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [multiplyElementaryNielsenEndomorphism, hz]

@[simp] private theorem multiplyElementaryNielsenEndomorphismInv_apply_fst
    (basis : FreeGroupBasis X F) (x y : X) :
    multiplyElementaryNielsenEndomorphismInv basis x y (basis x) =
      basis x * (basis y)⁻¹ := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [multiplyElementaryNielsenEndomorphismInv]

@[simp] private theorem multiplyElementaryNielsenEndomorphismInv_apply_of_ne
    (basis : FreeGroupBasis X F) (x y : X) {z : X} (hz : z ≠ x) :
    multiplyElementaryNielsenEndomorphismInv basis x y (basis z) = basis z := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [multiplyElementaryNielsenEndomorphismInv, hz]

/-- The `(T2)` transvection automorphism relative to `basis`. -/
def elementaryNielsenTransvection
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) : MulAut F :=
  MonoidHom.toMulEquiv
    (multiplyElementaryNielsenEndomorphism basis x y)
    (multiplyElementaryNielsenEndomorphismInv basis x y)
    (by
      apply basis.ext_hom
      intro z
      by_cases hz : z = x
      · subst z
        rw [MonoidHom.comp_apply, multiplyElementaryNielsenEndomorphism_apply_fst, map_mul,
          multiplyElementaryNielsenEndomorphismInv_apply_fst,
          multiplyElementaryNielsenEndomorphismInv_apply_of_ne basis x y hxy.symm]
        simp
      · rw [MonoidHom.comp_apply,
          multiplyElementaryNielsenEndomorphism_apply_of_ne basis x y hz,
          multiplyElementaryNielsenEndomorphismInv_apply_of_ne basis x y hz]
        simp)
    (by
      apply basis.ext_hom
      intro z
      by_cases hz : z = x
      · subst z
        rw [MonoidHom.comp_apply, multiplyElementaryNielsenEndomorphismInv_apply_fst, map_mul,
          map_inv, multiplyElementaryNielsenEndomorphism_apply_fst,
          multiplyElementaryNielsenEndomorphism_apply_of_ne basis x y hxy.symm]
        simp
      · rw [MonoidHom.comp_apply,
          multiplyElementaryNielsenEndomorphismInv_apply_of_ne basis x y hz,
          multiplyElementaryNielsenEndomorphism_apply_of_ne basis x y hz]
        simp)

/-- The transvection sends the moved basis element to its product with the companion basis
element. -/
@[simp] theorem elementaryNielsenTransvection_apply_fst
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) :
    elementaryNielsenTransvection basis x y hxy (basis x) = basis x * basis y := by
  simp [elementaryNielsenTransvection]

/-- The transvection fixes every basis element other than the moved one. -/
@[simp] theorem elementaryNielsenTransvection_apply_of_ne
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) {z : X} (hz : z ≠ x) :
    elementaryNielsenTransvection basis x y hxy (basis z) = basis z := by
  simp [elementaryNielsenTransvection, hz]

/-- The inverse transvection sends the moved basis element to its product with the inverse of the
companion basis element. -/
@[simp] theorem elementaryNielsenTransvection_inv_apply_fst
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) :
    (elementaryNielsenTransvection basis x y hxy)⁻¹ (basis x) =
      basis x * (basis y)⁻¹ := by
  simp [elementaryNielsenTransvection]

/-- The inverse transvection fixes every basis element other than the moved one. -/
@[simp] theorem elementaryNielsenTransvection_inv_apply_of_ne
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) {z : X} (hz : z ≠ x) :
    (elementaryNielsenTransvection basis x y hxy)⁻¹ (basis z) = basis z := by
  simp [elementaryNielsenTransvection, hz]

/-- The subgroup `Aut_f(F)` generated by the elementary Nielsen automorphisms relative to the
chosen basis `basis`. -/
def elementaryNielsenAutomorphismSubgroup (basis : FreeGroupBasis X F) : Subgroup (MulAut F) :=
  Subgroup.closure
    (Set.range (basis.elementaryNielsenInversion) ∪
      Set.range fun xy : {p : X × X // p.1 ≠ p.2} ↦
        basis.elementaryNielsenTransvection xy.1.1 xy.1.2 xy.2)

/-- Each inversion generator belongs to the elementary Nielsen automorphism subgroup. -/
theorem elementaryNielsenInversion_mem_subgroup
    (basis : FreeGroupBasis X F) (x : X) :
    basis.elementaryNielsenInversion x ∈ basis.elementaryNielsenAutomorphismSubgroup := by
  exact Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)

/-- Each transvection generator belongs to the elementary Nielsen automorphism subgroup. -/
theorem elementaryNielsenTransvection_mem_subgroup
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) :
    basis.elementaryNielsenTransvection x y hxy ∈ basis.elementaryNielsenAutomorphismSubgroup := by
  exact Subgroup.subset_closure (Or.inr ⟨⟨(x, y), hxy⟩, rfl⟩)

/-- Every finite family of elements can be matched by an elementary Nielsen automorphism to its image under any prescribed automorphism. -/
theorem exists_elementaryNielsenAutomorphism_eq_on_finite_family
    (basis : FreeGroupBasis X F) {ι : Type*} [Finite ι] (u : ι → F) (α : MulAut F) :
    ∃ β ∈ basis.elementaryNielsenAutomorphismSubgroup, ∀ i, β (u i) = α (u i) := sorry

/-- For a finite basis, the subgroup generated by elementary Nielsen automorphisms is the full automorphism group. -/
theorem elementaryNielsenAutomorphismSubgroup_eq_top_of_finite
    (basis : FreeGroupBasis X F) [Finite X] :
    basis.elementaryNielsenAutomorphismSubgroup = ⊤ := sorry


end FreeGroupBasis
