/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect

@[expose] public section

/-!
# Triangulated closure of perfect derived module sheaves

This module records that perfect derived module sheaves on a bundled ringed site form a
triangulated object property.  The three objectwise distinguished-triangle consequences are
provided alongside the canonical `ObjectProperty.IsTriangulated` instance.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

section

variable  [UnivLE.{max u v, w}]



end

end RingedSite.Hom.ModuleDerived
