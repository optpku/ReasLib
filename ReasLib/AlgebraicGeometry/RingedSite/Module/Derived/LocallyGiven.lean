/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Derived.LocallyGiven
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization

/-!
# Locally given derived modules on a ringed site

A locally given derived glueing datum on a ringed site `X` consists of a functor
`u : B ⥤ X`, objects `E_U` of `ModuleDerived (X.localization (u.obj U))`, and
restriction isomorphisms `ρ_a` compatible with composition.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape
open RingedSite
open RingedSite.Hom

noncomputable section

universe u v w z uB vB

namespace RingedSite.ModuleDerived

variable  [UnivLE.{max u v, z}]

variable {B : Type uB} [Category.{vB} B]

end RingedSite.ModuleDerived
