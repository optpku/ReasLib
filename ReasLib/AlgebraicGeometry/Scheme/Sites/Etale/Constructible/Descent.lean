/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Ind
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Closure
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Descent tools for constructible étale sheaves

This module re-exports inverse image on small étale sites and the categorical tools
for filtered-colimit generation and closure properties of constructible sheaves.
It also brings together étale and quasi-separated morphisms for descent questions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

variable {X Y : Scheme.{u}}
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]

end CategoryTheory.Sheaf
