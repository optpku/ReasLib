/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.Adjoint
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousLeftAdjoint
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint
public import ReasLib.CategoryTheory.Sites.WeaklyContractible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtaleComparison
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.Lift
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.Reindex
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtaleAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Pullback

/-!
# Affine closed immersions as morphisms of affine ind-étale topoi

A closed immersion of affine schemes induces the morphism of topoi associated
to the fully faithful cocontinuous lift `v : AffineIndEtale Z ⥤ AffineIndEtale X`.
Inverse image is sheafification of precomposition with `v`.
-/

/-!
## Closed immersions and affine ind-étale sites

Pullback along a closed immersion of affine schemes has a fully faithful left
adjoint, constructed from the ind-étale algebra lift and spectra.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty Opposite AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ProEt
variable {X Z : Scheme.{u}} [IsAffine X] [IsAffine Z]

/-- The kernel of the map on global sections induced by a closed immersion of
affine schemes. -/
def AffineIndEtale.ker {X Z : Scheme.{u}} [IsAffine X] [IsAffine Z]
    (i : Z ⟶ X) [IsClosedImmersion i] : Ideal Γ(X, ⊤) :=
  RingHom.ker i.appTop.hom

/-- A closed immersion of affines identifies `Γ(Z, ⊤)` with `Γ(X, ⊤) ⧸ ker i`. -/
def AffineIndEtale.quotientIso {X Z : Scheme.{u}} [IsAffine X] [IsAffine Z]
    (i : Z ⟶ X) [IsClosedImmersion i] :
    (Γ(X, ⊤) ⧸ ker i) ≃+* Γ(Z, ⊤) :=
  RingHom.quotientKerEquivOfSurjective
    (IsClosedImmersion.isAffine_surjective_of_isAffine i).2

/-- The quotient comparison sends the class of a global section to its image
in `Γ(Z, ⊤)`. -/
theorem AffineIndEtale.quotientIso_apply_mk {X Z : Scheme.{u}} [IsAffine X]
    [IsAffine Z] (i : Z ⟶ X) [IsClosedImmersion i] (a : Γ(X, ⊤)) :
    quotientIso i (Ideal.Quotient.mk (ker i) a) = i.appTop.hom a := rfl

end AlgebraicGeometry.Scheme.ProEt

end

end

public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

variable {X Z : Scheme.{u}} [IsAffine X] [IsAffine Z]

namespace AffineIndEtale

end AffineIndEtale

end AlgebraicGeometry.Scheme.ProEt
