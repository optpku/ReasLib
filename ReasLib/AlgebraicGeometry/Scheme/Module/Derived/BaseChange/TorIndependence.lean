/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn

/-!
# Tor independence and derived base change

This module brings together the derived base-change comparison and
Tor independence for schemes over a common base. It also exports the
full subcategory of derived modules with quasicoherent cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TorIndependentBaseChange

variable {X' X S' S : Scheme.{u}}

end AlgebraicGeometry.Scheme.TorIndependentBaseChange
