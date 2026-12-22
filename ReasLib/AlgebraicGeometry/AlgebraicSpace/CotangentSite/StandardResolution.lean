/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import ReasLib.Algebra.Category.CommRingCat.Under.FreeAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Generators
public import ReasLib.CategoryTheory.Endofunctor.Iteration.Natural
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.AffineRealization

/-!
# Standard affine cosimplicial objects in `C_{X/Λ}`

The standard polynomial resolution of the section algebra of an étale chart gives a
functorial cosimplicial affine presentation over that chart.
-/

@[expose] public section

open CategoryTheory
open Opposite
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.Scheme
open MvPolynomial
open scoped AlgebraicGeometry Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent

variable (Λ : CommRingCat.{u})

/-- The over-object `𝔸(σ; Spec Λ)` in `Over (Spec Λ)`. -/
abbrev affineSpaceOver (σ : Type u) : Over (Spec Λ) :=
  Over.mk (𝔸(σ; Spec Λ) ↘ Spec Λ)

/-- The ring `𝒪_X(U)` as the target of the structure map of `U` over `Spec Λ`. -/
def sectionsUnder {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X) : Under Λ :=
  Under.mk (OverSpec.baseRingHom ((smallEtaleToOver X).obj U))

/-- The generating type of the degree-`n` standard polynomial algebra of `𝒪_X(U)` over `Λ`. -/
def standardGens {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X) (n : SimplexCategory) :
    Type u :=
  (CommRingCat.Under.FreeAlgebra.carrier Λ).obj
    ((Endofunctor.iterate (CommRingCat.Under.FreeAlgebra.comonadFunctor Λ) n.len).obj (sectionsUnder Λ U))

/-- The degree-`n` standard polynomial algebra of `𝒪_X(U)` over `Λ`, as the free `Λ`-algebra
on `standardGens Λ U n`. -/
def siteStandardTerm {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X) (n : SimplexCategory) :
    Under Λ :=
  CommRingCat.Under.FreeAlgebra.algebraic Λ (standardGens Λ U n)

/-- The augmentation from the `(n+1)`-fold free-algebra iterate onto `𝒪_X(U)`. -/
def standardAugmentationIterate {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X)
    (n : SimplexCategory) :
    (Endofunctor.iterate (CommRingCat.Under.FreeAlgebra.comonadFunctor Λ) (n.len + 1)).obj (sectionsUnder Λ U) ⟶
      sectionsUnder Λ U :=
  Endofunctor.iterate.fold (CommRingCat.Under.FreeAlgebra.comonadFunctor Λ)
    ((CategoryTheory.CommRingCat.Under.PolynomialResolution.counit Λ).app (sectionsUnder Λ U)) (n.len + 1)

/-- The family of global sections classifying `U ⟶ 𝔸(standardGens Λ U n; Spec Λ)`. -/
def standardFamily {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X) (n : SimplexCategory) :
    standardGens Λ U n → Γ(((smallEtaleToOver X).obj U).left, ⊤) :=
  fun x ↦
    (standardAugmentationIterate Λ U n).right (CommRingCat.Under.FreeAlgebra.generator Λ x)

/-- The morphism `U ⟶ 𝔸(standardGens Λ U n; Spec Λ)` over `Spec Λ` classified by
`standardFamily`. -/
def standardOverHom {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X) (n : SimplexCategory) :
    (smallEtaleToOver X).obj U ⟶ affineSpaceOver Λ (standardGens Λ U n) :=
  Over.homMk
    (AffineSpace.homOfVector ((smallEtaleToOver X).obj U).hom (standardFamily Λ U n))
    (AffineSpace.homOfVector_over _ _)

/-- The algebra map of iterated standard terms induced by a simplex operator. -/
def standardTermHomIterate {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X)
    {n m : SimplexCategory} (f : n ⟶ m) :
    (Endofunctor.iterate (CommRingCat.Under.FreeAlgebra.comonadFunctor Λ) (m.len + 1)).obj (sectionsUnder Λ U) ⟶
      (Endofunctor.iterate (CommRingCat.Under.FreeAlgebra.comonadFunctor Λ) (n.len + 1)).obj (sectionsUnder Λ U) :=
  (EndofunctorResolution.simplicial.map
      (CategoryTheory.CommRingCat.Under.PolynomialResolution.counit Λ)
      (CategoryTheory.CommRingCat.Under.PolynomialResolution.comultiplication Λ) f.op).app
    (sectionsUnder Λ U)

/-- The polynomial-model image of a generator of the source term under a simplex operator. -/
def standardPolyImage {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X)
    {n m : SimplexCategory} (f : n ⟶ m) (x : standardGens Λ U m) :
    MvPolynomial (standardGens Λ U n) Λ :=
  (CommRingCat.Under.FreeAlgebra.toPolynomial Λ (standardGens Λ U n)).right
    ((standardTermHomIterate Λ U f).right (CommRingCat.Under.FreeAlgebra.generator Λ x))

/-- The family of coordinates of `𝔸(σ_n)` classifying the affine-space map of a simplex
operator. -/
def standardCoordFamily {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X)
    {n m : SimplexCategory} (f : n ⟶ m) :
    standardGens Λ U m → Γ(𝔸(standardGens Λ U n; Spec Λ), ⊤) :=
  fun x ↦
    (MvPolynomial.eval₂Hom
        (((Scheme.ΓSpecIso Λ).inv ≫
            (𝔸(standardGens Λ U n; Spec Λ) ↘ Spec Λ).appTop).hom)
        (AffineSpace.coord (Spec Λ)))
      (standardPolyImage Λ U f x)

/-- The morphism of polynomial affine spaces over `Spec Λ` induced by a simplex operator. -/
def standardAffineSpaceHom {X : AlgebraicSpace (Spec Λ)} (U : smallEtaleSite X)
    {n m : SimplexCategory} (f : n ⟶ m) :
    affineSpaceOver Λ (standardGens Λ U n) ⟶ affineSpaceOver Λ (standardGens Λ U m) :=
  Over.homMk
    (AffineSpace.homOfVector (𝔸(standardGens Λ U n; Spec Λ) ↘ Spec Λ)
      (standardCoordFamily Λ U f))
    (AffineSpace.homOfVector_over _ _)

end AlgebraicGeometry.AlgebraicSpace.Cotangent
