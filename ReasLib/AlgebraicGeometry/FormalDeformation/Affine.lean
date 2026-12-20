/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra
public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic

/-!
# Global sections comparison of affine scheme deformations

The functor of deformation categories sending a flat deformation `(A, Y)` of
`Spec(P)` to the flat `A`-algebra `Γ(Y, ⊤)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace FlatSchemeCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

variable (Λ k) (P : Type u) [CommRing P] [Algebra k P]

private theorem globalSectionsSpec_comp {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (Scheme.ΓSpecIso R).inv ≫ ((Spec.map f).appTop ≫ (Spec.map g).appTop) ≫
      (Scheme.ΓSpecIso T).hom = f ≫ g := by
  rw [Category.assoc, Scheme.ΓSpecIso_naturality,
    Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The structure morphism `Spec(P) ⟶ Spec(k)` of an affine scheme over the residue object. -/
def specStructureHom :
    Spec (CommRingCat.of P) ⟶
      Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier) :=
  Spec.map (CommRingCat.ofHom (algebraMap k P))

/-- `specStructureHom` is `Spec.map` of `algebraMap k P`. -/
theorem specStructureHom_spec :
    specStructureHom Λ k P = Spec.map (CommRingCat.ofHom (algebraMap k P)) :=
  rfl

/-- The structure morphism of `Spec(P)` over `k` is flat. -/
instance instFlat_specStructureHom : AlgebraicGeometry.Flat (specStructureHom Λ k P) := by
  change AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (algebraMap k P)))
  apply AlgebraicGeometry.Flat.SpecMap_iff.mpr
  exact (RingHom.flat_algebraMap_iff (R := k) (S := P)).mpr inferInstance

end FlatSchemeCat
