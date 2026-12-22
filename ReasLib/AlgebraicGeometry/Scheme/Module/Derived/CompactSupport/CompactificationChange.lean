/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat.Coproduct
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.TermwiseFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Homology.BifunctorShift
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal.Cochain
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import Mathlib.Topology.Sheaves.CommRingCat
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Bounded.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TorDimension.Morphism
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ExtensionByZero
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.IdealPowerDuality
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.TensorPresentation
public import ReasLib.CategoryTheory.Pro.RepresentedHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Compactification

/-!
# Common refinements of compactifications

For a separated finite-type scheme over a field, `denseCommonCompactification`
uses cofilteredness of the category of compactifications and initiality of the dense
compactifications to choose a common refinement with dense interior.
`denseCommonToLeft` and `denseCommonToRight` give its maps to the two
compactifications. The ambient map of any refinement commutes with the structure
morphisms to the base field spectrum.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
open DeligneSystem
variable {k : Type u} [Field k] {X Y U : Scheme.{u}}
variable [IsNoetherian X] [IsNoetherian Y] [IsNoetherian U]
variable (f : X ⟶ Y) [IsProper f]
variable (q : Y ⟶ Spec (CommRingCat.of k)) [IsProper q]

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
open Scheme.Compactification DeligneSystem
variable {k : Type u} [Field k]
variable (U : Scheme.FiniteTypeSeparatedOver (Spec (CommRingCat.of k)))

/-- The ambient map of a refinement preserves the structure morphism. -/
theorem compactificationMap_base {P Q : Of (Spec (CommRingCat.of k)) U.obj} (g : P ⟶ Q) :
    Of.ambientMap g ≫ Q.obj.right.hom = P.obj.right.hom := g.hom.right.w

/-- The existing cofiltered compactification and initial dense-interior owners
choose a common dense refinement; no comparison isomorphism is chosen. -/
def denseCommonCompactification (P Q : Of (Spec (CommRingCat.of k)) U.obj) :
    DenseOf (Spec (CommRingCat.of k)) U.obj :=
  -- Local instance justification (proof-local temporary data): P itself witnesses that the fixed-interior compactification category is nonempty.
  letI : Nonempty (Of (Spec (CommRingCat.of k)) U.obj) := ⟨P⟩
  Functor.Initial.lift (DenseOf.inclusion (Spec (CommRingCat.of k)) U.obj)
    (IsCofiltered.min P Q)

/-- The specified common-refinement arrow to the first compactification. -/
def denseCommonToLeft (P Q : Of (Spec (CommRingCat.of k)) U.obj) :
    (denseCommonCompactification U P Q).obj ⟶ P :=
  -- Local instance justification (proof-local temporary data): use the existing object P for the cofiltered-category nonemptiness boundary.
  letI : Nonempty (Of (Spec (CommRingCat.of k)) U.obj) := ⟨P⟩
  Functor.Initial.homToLift (DenseOf.inclusion (Spec (CommRingCat.of k)) U.obj)
      (IsCofiltered.min P Q) ≫ IsCofiltered.minToLeft P Q

/-- The specified common-refinement arrow to the second compactification. -/
def denseCommonToRight (P Q : Of (Spec (CommRingCat.of k)) U.obj) :
    (denseCommonCompactification U P Q).obj ⟶ Q :=
  -- Local instance justification (proof-local temporary data): use the existing object P for the cofiltered-category nonemptiness boundary.
  letI : Nonempty (Of (Spec (CommRingCat.of k)) U.obj) := ⟨P⟩
  Functor.Initial.homToLift (DenseOf.inclusion (Spec (CommRingCat.of k)) U.obj)
      (IsCofiltered.min P Q) ≫ IsCofiltered.minToRight P Q

open CategoryTheory.MonoidalClosed

variable (U' : Scheme.FiniteTypeSeparatedOver (Spec (CommRingCat.of k)))

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
