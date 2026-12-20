/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ClosedSubset.Derived.Supported
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived modules supported on a closed subset of a ringed space

This file gives the coefficient-generic supported-derived equivalence and coreflection their
ringed-space vocabulary.  All mathematical constructions are owned by
`SheafOfModules.ClosedSubset`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset

variable (X : RingedSpace.{u}) (Z : Closeds X)

/-- The full subcategory of derived `𝒪_X`-modules whose cohomology is supported on `Z`. -/
@[stacks 0AEF "ringed-space supported derived modules"]
abbrev SupportedDerived :=
  RingedSpace.ModuleDerived.SupportedOn (X := X) (Z : Set X)

namespace Derived.Pushforward

end Derived.Pushforward

namespace SupportedDerived

/-- The inclusion of supported derived modules into all derived `𝒪_X`-modules. -/
@[stacks 0AEF "ringed-space supported derived inclusion"]
abbrev inclusion : ClosedSubset.SupportedDerived X Z ⥤ RingedSpace.ModuleDerived X :=
  RingedSpace.ModuleDerived.SupportedOn.inclusion (X := X) (Z : Set X)

end SupportedDerived

end AlgebraicGeometry.RingedSpace.ClosedSubset
