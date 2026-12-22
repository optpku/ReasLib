/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Derived
public import ReasLib.RingTheory.RingHom.PseudoCoherent.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import
  ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Amplitude
import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.StageComparison
import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower.Cone
import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.RepresentedHom
import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Shift
import Mathlib.Order.WithBotTop
import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Coextension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Amplitude
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.StageComparison
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower.Cone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.RepresentedHom
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Shift
public import Mathlib.Order.WithBotTop
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded

/-!
# Bounded-below categories for affine pushforward

`PushforwardQCohPlus` is the bounded-below derived category of modules with
quasicoherent cohomology over the pushed-forward structure sheaf
`f_*𝒪_Y`. The functor `rightAdjointAmbient` restricts the input of a chosen
right adjoint to bounded-below complexes and regards its output as a
complex in the ambient derived category of modules on `Y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open DerivedCategory.TStructure
open DerivedCategory.Plus
open DerivedCategory.Plus.CohomologyIn
open AlgebraicGeometry
open RingedSpace.Hom RingedSpace.ModuleDerived
open RingedSpace.Hom.PushforwardStructure
open SheafOfModules.RingedSite.DerivedCoextension
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X Y : Scheme.{u}}

/-- The bounded-below derived category of modules with quasi-coherent cohomology over the
pushed-forward structure sheaf `f_*𝒪_Y`. -/
abbrev PushforwardQCohPlus (f : Y ⟶ X) :=
  CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty
      (target f.toShHom))

/-- The chosen right adjoint to derived pushforward, viewed as an ambient functor on
bounded-below objects. -/
noncomputable abbrev rightAdjointAmbient
    (a : DerivedQCoh X ⥤ DerivedQCoh Y) :
    Plus X ⥤ RingedSpace.ModuleDerived Y.toRingedSpace :=
  toUnbounded
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙ a ⋙
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).ι

end AlgebraicGeometry.Scheme.DerivedQCoh
