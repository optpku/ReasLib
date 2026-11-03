/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Reindex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicGeometry.Modules.Tilde

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf ComplexShape HomologicalComplex
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

/-- The evaluation of the canonical polynomial self-presentation of the section-ring map. -/
@[no_expose]
noncomputable def affineEvaluation
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) : MvPolynomial Γ(X, U) Γ(Y, V) →+* Γ(X, U) :=
  MvPolynomial.eval₂Hom (f.sectionsMapAlong V U e) id

/-- The canonical polynomial map from the self-presentation of the affine section-ring map to
the sections on `U` of the canonical sheaf polynomial presentation of `f`. -/
@[no_expose]
noncomputable def affinePolynomialMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) :
    MvPolynomial Γ(X, U) Γ(Y, V) →+*
      (CategoryTheory.Sheaf.FreeAlgebra.Presentation.underlying
        ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
        (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).obj.obj (Opposite.op U) :=
  MvPolynomial.eval₂Hom
    ((((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        f.toShHom.hom.base).unit.app Y.sheaf).hom.app (Opposite.op V) ≫
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf).obj.map
        (homOfLE e).op ≫
      (CategoryTheory.Sheaf.FreeAlgebra.Presentation.base
        ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
        (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).hom.app
          (Opposite.op U)).hom)
    ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.generator
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
      (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).hom.app (Opposite.op U))

end AlgebraicGeometry.Scheme.Hom.NaiveCotangent
