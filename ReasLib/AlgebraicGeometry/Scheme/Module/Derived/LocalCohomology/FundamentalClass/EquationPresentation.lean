/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant
public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.Decomposition
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Coproduct
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.CategoryTheory.GradedObject.Total.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.Quotient
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricAlgebra.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Exterior
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion

/-!
# Affine equation charts for the local cohomology fundamental class

An `EquationPresentation` records an affine open and a finite list of sections
generating the ideal of a closed immersion on that open. It provides the restricted
immersion and the coefficient functor given by restricting to the chart, pulling
back to the closed subscheme, and pushing forward again.

The cartesian restriction square gives a canonical comparison between the two
pullback composites for the coefficient sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape Opposite
  TopologicalSpace
open SheafOfModules.ClosedSubset
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.LocalCohomology

variable {X Z : Scheme.{u}}

/-- An affine equation chart for a closed immersion: an affine carrier together with `c`
equations generating the restricted kernel ideal. -/
structure EquationPresentation.{v} {X Z : Scheme.{v}} (i : Z ⟶ X)
    [IsClosedImmersion i] (c : ℕ) where
  /-- The ambient open on which the presentation is defined. -/
  carrier : X.Opens
  /-- The ambient open of an equation chart is affine. -/
  isAffine : IsAffineOpen carrier
  /-- The `c` local equations defining the restricted closed immersion. -/
  generators : Fin c → Γ(carrier.toScheme, ⊤)
  /-- The equations generate the kernel ideal sheaf of the restricted closed immersion. -/
  equations :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range generators)) =
      i.ker.comap carrier.ι

namespace EquationPresentation

/-- The closed immersion obtained by restricting the ambient closed immersion to an equation
chart. -/
abbrev restrictedImmersion {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) : (i ⁻¹ᵁ P.carrier).toScheme ⟶ P.carrier.toScheme :=
  i ∣_ P.carrier

/-- The coefficient module restricted to the open of an equation presentation. -/
abbrev coefficients {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) (ℱ : Scheme.QCoh X) : P.carrier.toScheme.Modules :=
  (Scheme.Modules.restrictFunctor P.carrier.ι).obj ((Scheme.QCoh.inclusion X).obj ℱ)

/-- The local coefficient after pullback to the restricted closed subscheme and pushforward
to the ambient equation chart. -/
noncomputable def localCoefficientFunctor {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) :
    Scheme.QCoh X ⥤ P.carrier.toScheme.Modules :=
  Scheme.QCoh.inclusion X ⋙ Scheme.Modules.restrictFunctor P.carrier.ι ⋙
    Scheme.Modules.pullback P.restrictedImmersion ⋙
    Scheme.Modules.pushforward P.restrictedImmersion

/-- The cartesian restriction square underlying an equation chart, viewed as a square of
ringed spaces. -/
theorem restrictionSquare {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) :
    CommSq (i ⁻¹ᵁ P.carrier).ι.toShHom P.restrictedImmersion.toShHom
      i.toShHom P.carrier.ι.toShHom :=
  (isPullback_morphismRestrict i P.carrier).flip.toCommSq.map
    (Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace)

/-- The canonical pullback-composition comparison for the coefficient module on an equation
chart. -/
noncomputable def coefficientBaseChange {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) (ℱ : Scheme.QCoh X) :
    (Scheme.Modules.pullback (i ⁻¹ᵁ P.carrier).ι).obj
        ((Scheme.Modules.pullback i).obj ((Scheme.QCoh.inclusion X).obj ℱ)) ⟶
      (Scheme.Modules.pullback P.restrictedImmersion).obj (P.coefficients ℱ) :=
  (RingedSpace.Hom.BaseChange.pullbackIso (restrictionSquare P)).inv.app
      ((Scheme.QCoh.inclusion X).obj ℱ) ≫
    (Scheme.Modules.pullback P.restrictedImmersion).map
      ((Scheme.Modules.restrictFunctorIsoPullback P.carrier.ι).inv.app
        ((Scheme.QCoh.inclusion X).obj ℱ))

end EquationPresentation

end AlgebraicGeometry.Scheme.Hom.LocalCohomology

end
