/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtale
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.Objects

/-!
# Spectra and global sections of affine ind-étale objects
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty Opposite AlgebraicGeometry CommAlgCat
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ProEt

/-- Global sections of an affine ind-étale object are an algebra over the base. -/
instance AffineIndEtale.instAlgebra (S : Scheme.{u}) [IsAffine S]
    (U : AffineIndEtale S) : Algebra Γ(S, ⊤) Γ(U.obj.left, ⊤) :=
  (U.obj.hom.appTop).hom.toAlgebra

/-- The structure map of `AffineIndEtale.instAlgebra` is the map on global sections. -/
theorem AffineIndEtale.algebraMap_eq (S : Scheme.{u}) [IsAffine S]
    (U : AffineIndEtale S) :
    algebraMap Γ(S, ⊤) Γ(U.obj.left, ⊤) = (U.obj.hom.appTop).hom := rfl

/-- The spectrum of an ind-étale `Γ(S, ⊤)`-algebra, as a scheme over `S`. -/
def AffineIndEtale.specHom (S : Scheme.{u}) [IsAffine S]
    (C : CommAlgCat.IndEtale.{u} Γ(S, ⊤)) :
    Spec (CommRingCat.of (C : Type u)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) C)) ≫ S.isoSpec.inv

end AlgebraicGeometry.Scheme.ProEt

end

end

public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

end AlgebraicGeometry.Scheme.ProEt
