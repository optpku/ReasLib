/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import ReasLib.AlgebraicGeometry.Morphisms.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

/-!
# Local quasi-finiteness across finite-order thickenings

In a cartesian morphism to a finite-order thickening, the map on the closed
subschemes is locally quasi-finite if and only if the ambient map is. The closed
immersion of the target induces isomorphisms on residue fields, so the fibers
over corresponding points agree. Surjectivity of the immersion lets these fibers
test local quasi-finiteness over the entire ambient target.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Thickening.Hom

private theorem isIso_residueFieldMap_of_isClosedImmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsClosedImmersion f] (x : X) : IsIso (f.residueFieldMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  have h : Function.Surjective (Y.residue (f x) ≫ f.residueFieldMap x) := by
    rw [Scheme.residue_residueFieldMap]
    exact (X.residue_surjective x).comp (f.stalkMap_surjective x)
  exact Function.Surjective.of_comp (g := Y.residue (f x)) h

private theorem locallyQuasiFinite_of_isPullback {P X Y Z : Scheme.{u}}
    {i : P ⟶ X} {f : P ⟶ Y} {f' : X ⟶ Z} {j : Y ⟶ Z}
    (sq : IsPullback i f f' j) [IsClosedImmersion j] [Surjective j]
    (hf : LocallyQuasiFinite f) : LocallyQuasiFinite f' := by
  letI := hf
  apply LocallyQuasiFinite.of_fiberToSpecResidueField
  intro y
  obtain ⟨y, rfl⟩ := j.surjective y
  haveI := isIso_residueFieldMap_of_isClosedImmersion j y
  haveI : LocallyQuasiFinite (f.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyQuasiFinite (pullback.snd f (Y.fromSpecResidueField y)))
  haveI : IsIso (Spec.map (j.residueFieldMap y)) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (j.residueFieldMap y).op))
  let sqf := isPullback_fiberToSpecResidueField_of_isPullback sq y
  haveI : IsIso sqf.cone.fst := sqf.isIso_fst_of_isIso
  letI : MorphismProperty.RespectsIso @LocallyQuasiFinite.{u} :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      (fun _ _ g (_ : IsIso g) ↦ inferInstance)
  have hcomp : LocallyQuasiFinite
      (f.fiberToSpecResidueField y ≫ Spec.map (j.residueFieldMap y)) :=
    MorphismProperty.comp_mem @LocallyQuasiFinite.{u} _ _ inferInstance
      (inferInstanceAs (LocallyQuasiFinite (Spec.map (j.residueFieldMap y))))
  exact (MorphismProperty.cancel_left_of_respectsIso @LocallyQuasiFinite.{u}
    sqf.cone.fst (f'.fiberToSpecResidueField (j y))).mp (sqf.w.symm ▸ hcomp)

private theorem nonempty_fiberHomeomorph_of_isPullback {P X Y Z : Scheme.{u}}
    {i : P ⟶ X} {f : P ⟶ Y} {f' : X ⟶ Z} {j : Y ⟶ Z}
    (sq : IsPullback i f f' j) [IsClosedImmersion j] (y : Y) :
    Nonempty (f.fiber y ≃ₜ f'.fiber (j y)) := by
  haveI := isIso_residueFieldMap_of_isClosedImmersion j y
  let sqf := isPullback_fiberToSpecResidueField_of_isPullback sq y
  haveI : IsIso sqf.cone.fst := sqf.isIso_fst_of_isIso
  exact ⟨sqf.cone.fst.homeomorph⟩

private theorem equidimensionalSpace_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : TopologicalSpace.EquidimensionalSpace X) :
    TopologicalSpace.EquidimensionalSpace Y := by
  have hpre (Z : irreducibleComponents Y) :
      e ⁻¹' (Z : Set Y) ∈ irreducibleComponents X := by
    apply preimage_mem_irreducibleComponents Z.property e.isOpenEmbedding
    simpa [Set.range_eq_univ.mpr e.surjective] using Z.property.1.1
  constructor
  intro Z₁ Z₂
  let e₁ : (e ⁻¹' (Z₁ : Set Y)) ≃ₜ Z₁ := e.subtype fun _ ↦ Iff.rfl
  let e₂ : (e ⁻¹' (Z₂ : Set Y)) ≃ₜ Z₂ := e.subtype fun _ ↦ Iff.rfl
  exact (IsHomeomorph.topologicalKrullDim_eq e₁ e₁.isHomeomorph).symm.trans
    ((h.topologicalKrullDim_eq ⟨_, hpre Z₁⟩ ⟨_, hpre Z₂⟩).trans
      (IsHomeomorph.topologicalKrullDim_eq e₂ e₂.isHomeomorph))

set_option backward.isDefEq.respectTransparency false in
/-- In a cartesian morphism to a finite-order thickening, the closed and ambient maps are
simultaneously locally quasi-finite. -/
theorem locallyQuasiFinite_iff_of_isPullback {T U : Thickening.{u}} (g : T ⟶ U)
    (sq : IsPullback T.hom g.left g.right U.hom) [IsFiniteOrderThickening U.hom] :
    LocallyQuasiFinite g.left ↔ LocallyQuasiFinite g.right := by
  letI : IsClosedImmersion U.hom := U.prop.toIsClosedImmersion
  letI : Surjective U.hom := U.prop.toSurjective
  constructor
  · intro h
    exact locallyQuasiFinite_of_isPullback sq h
  · intro h
    exact MorphismProperty.of_isPullback sq h

end AlgebraicGeometry.Thickening.Hom
