/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocallyGiven.Gluing

/-!
# Compatible isomorphisms of solutions and uniform lower bounds

Compatibility of solution isomorphisms and uniform lower cohomological bounds
are re-exported from the derived-module gluing library.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite RingedSite.Hom RingedSite.ModuleDerived

universe u v w uB vB

