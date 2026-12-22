/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.Algebra.Homology.Embedding.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DifferentialOperator
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialOperator
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.FiniteOrder
public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.Embedding.Bifunctor

/-!
# Direct image for the de Rham Künneth comparison

For a morphism of ringed spaces, `stagedFormPushforward` first takes the direct
image along the underlying continuous map and then restricts scalars along the
structure-sheaf map. `stagedFormPushforwardIso` identifies this composite with
the usual direct image functor on modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry.RingedSpace AlgebraicGeometry.Scheme.Hom
open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.DeRham.Kunneth

/-- Direct image followed by restriction along the structure-sheaf map. -/
noncomputable abbrev stagedFormPushforward
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) : X.Modules ⥤ Y.Modules :=
  TopCat.Sheaf.DeRham.DirectImage.modules f.hom.base X.sheaf ⋙
    restrictionAlong (J := Opens.grothendieckTopology Y)
      (RingedSpace.Hom.commRingSheafPushforwardMap f)

/-- The staged direct image of modules agrees with the ringed-space direct image. -/
noncomputable def stagedFormPushforwardIso
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    stagedFormPushforward f ≅ RingedSpace.Hom.pushforward f :=
  SheafOfModules.pushforwardRestrictIso
    (TopCat.Sheaf.ringSheafOfCommMap
      (RingedSpace.Hom.commRingSheafPushforwardMap f))
    (TopCat.Sheaf.commRingSheafPushforwardId f.hom.base X.sheaf)

variable {S X Y : Scheme.{u}}

section Comparison

variable (a : X ⟶ S) (b : Y ⟶ S)

end Comparison

end AlgebraicGeometry.Scheme.DeRham.Kunneth
