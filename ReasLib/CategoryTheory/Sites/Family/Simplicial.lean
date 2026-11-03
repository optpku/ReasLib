/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.CategoryTheory.Sites.Family.Localization
public import ReasLib.CategoryTheory.Sites.Grothendieck.SimplicialTopos

/-!
# Simplicial site of a simplicial semi-representable object

A simplicial object `K` of `SR(C)` induces the simplicial object of sites
`n ↦ OverSite (K.obj n)`, with structure maps `overMap (K.map φ)` and stage
coverings `(overTopology J (K.obj n)).toPrecoverage`.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

variable (J : GrothendieckTopology C)

end CategoryTheory.SemiRepresentableFamily
