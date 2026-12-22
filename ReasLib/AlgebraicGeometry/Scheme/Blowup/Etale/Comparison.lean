/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Lift
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.DegreeOneQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.Functor.Exactness.Composition
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact

@[expose] public section

/-!
# Composition of direct images on the small étale site

For scheme morphisms `q : C ⟶ B` and `p : B ⟶ A`,
`abelianPushforwardAlong_comp` identifies the iterated direct image of
abelian sheaves on the small étale sites with direct image along `q ≫ p`.
The isomorphism is obtained from the corresponding inverse-image
isomorphism by adjunction and supplies the composition comparison used
in étale blowup diagrams.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Functor.RightDerived.Composition.BoundedBelow
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf

noncomputable section

universe w u

namespace AlgebraicGeometry.IsBlowup.Etale

variable {X X' : Scheme.{u}}
variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {A B : Scheme.{u}} (h : A ⟶ B),
    ((smallEtalePullback h).sheafPushforwardContinuous AddCommGrpCat.{u}
      B.smallEtaleTopology A.smallEtaleTopology).IsRightAdjoint]
variable [∀ Z : Scheme.{u},
    HasDerivedCategory.{w} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

/-- Direct image of abelian small-étale sheaves along a composite is the iterated direct image. -/
noncomputable def abelianPushforwardAlong_comp {A B C : Scheme.{u}}
    (p : B ⟶ A) (q : C ⟶ B) :
    abelianPushforwardAlong q ⋙ abelianPushforwardAlong p ≅
      abelianPushforwardAlong (q ≫ p) :=
  conjugateIsoEquiv
    (((smallEtalePullback p).sheafAdjunctionContinuous AddCommGrpCat.{u}
        A.smallEtaleTopology B.smallEtaleTopology).comp
      ((smallEtalePullback q).sheafAdjunctionContinuous AddCommGrpCat.{u}
        B.smallEtaleTopology C.smallEtaleTopology))
    ((smallEtalePullback (q ≫ p)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      A.smallEtaleTopology C.smallEtaleTopology)
    (etaleAbelianSheafPullback_comp p q).symm

end AlgebraicGeometry.IsBlowup.Etale

end

end
