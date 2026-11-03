/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ClosedSubset.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.SectionsWithSupport
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.ProjectionFormula.ClosedEmbedding
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact
public import ReasLib.CategoryTheory.Monoidal.Adjunction.SupportedTensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived module functors on closed subsets of ringed spaces

This file specializes the coefficient-generic bundled closed-subset API to the structure sheaf of
a ringed space. Mathematical constructions remain owned by
`SheafOfModules.ClosedSubset.Derived`; this namespace only supplies the ringed-space vocabulary.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset

variable (X : RingedSpace.{u}) (Z : Closeds X)

/-- Closed-subset module sheaves use their standard unbounded derived category. -/
@[reducible, instance]
noncomputable def modulesHasDerivedCategory :
    HasDerivedCategory (SheafOfModules.ClosedSubset.Modules X.ringCatSheaf Z) :=
  HasDerivedCategory.standard _

/-- The unbounded derived category of modules on a bundled closed subset of a ringed space. -/
@[stacks 0A3B "ringed-space closed-subset module derived category"]
abbrev ModuleDerived :=
  SheafOfModules.ClosedSubset.ModuleDerived X.ringCatSheaf Z

/-- The unbounded derived category of modules on the intrinsic ringed subspace carried by a
bundled closed subset. -/
@[stacks 0G75 "intrinsic closed-subspace module derived category"]
abbrev IntrinsicModuleDerived :=
  DerivedCategory (ringedSpace X Z).Modules

namespace Inclusion

end Inclusion

namespace Pushforward

end Pushforward

namespace SectionsWithSupport

end SectionsWithSupport

namespace Derived

end Derived

namespace Intrinsic

namespace Pullback

end Pullback

end Intrinsic

namespace Pullback

end Pullback

namespace Intrinsic

namespace Pushforward

end Pushforward

namespace SectionsWithSupport

end SectionsWithSupport

namespace Derived

end Derived

namespace Support

variable [(Opens.grothendieckTopology (TopCat.of Z)).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})]

/- The pushforward-side view is kept beside `tensorNatTrans`: it is often the more convenient
   interface when a calculation starts in the ambient derived category. -/

end Support

end Intrinsic

end AlgebraicGeometry.RingedSpace.ClosedSubset
