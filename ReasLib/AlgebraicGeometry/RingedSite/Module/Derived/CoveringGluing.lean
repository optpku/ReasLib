/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Derived.Restriction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization

/-!
# Covering-indexed derived glueing data

A covering family of derived modules on a ringed site records objects `E_i` on the
members of `{U_i ⟶ X}` together with cocycle isomorphisms `ρ_ij` on the fibre
products `U_i ×_X U_j`. A solution is a global object of
`ModuleDerived (C.localization X)` with compatible identifications on each `U_i`.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits
open RingedSite RingedSite.Hom
open SheafOfModules.Derived

noncomputable section

universe ι u v w

namespace RingedSite.ModuleDerived

variable  {X : C}
variable  [UnivLE.{max u v, w}]

namespace CoveringFamily

namespace Solution

end Solution

end CoveringFamily

end RingedSite.ModuleDerived
