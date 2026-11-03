/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Perfect

@[expose] public section

/-!
# Perfect derived modules on ringed sites

This module owns perfectness after passage to the derived category.  The complex-level property
and its full subcategory live in `Module/Complex/Perfect.lean`; a derived object is perfect when it
admits a representative from that property.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open RingedSite.Hom

noncomputable section

universe u v w

namespace RingedSite

section PerfectDerived

variable  [UnivLE.{max u v, w}]

namespace Hom.ModuleDerived

namespace Perfect

end Perfect

end Hom.ModuleDerived

end PerfectDerived

end RingedSite
