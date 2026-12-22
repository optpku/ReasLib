/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import Mathlib.Algebra.Homology.BifunctorShift
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition

/-!
# Comparisons of derived module pullbacks
-/

-- Private comparison constructions supply the explicit public isomorphisms.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor ComplexShape
open RingedSite
open Sheaf.InternalModule (underlyingApp)

noncomputable section

universe u v w uA vA

namespace CategoryTheory.SimplicialSites

/-- Identity on cochain complexes induces the identity on the homotopy category. -/
private def mapHomotopyCategoryIdIso {A : Type uA} [Category.{vA} A] [Preadditive A] :
    (𝟭 A).mapHomotopyCategory (up ℤ) ≅ 𝟭 (HomotopyCategory A (up ℤ)) :=
  Quotient.natIsoLift _
    (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexIdIso A (up ℤ))
      (HomotopyCategory.quotient A (up ℤ)))

section ToposHomComparisons

variable [UnivLE.{max u v, w}]

end ToposHomComparisons

section ToposHomIdComparisons

variable [UnivLE.{max u v, w}]

end ToposHomIdComparisons

end CategoryTheory.SimplicialSites
