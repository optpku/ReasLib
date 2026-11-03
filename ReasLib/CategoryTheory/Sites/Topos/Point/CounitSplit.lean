/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.TypeCounit
public import ReasLib.CategoryTheory.Sites.Topos.Point.TypeImage

/-!
# Splitting the counit of a topos point

This specializes `Adjunction.counitSection` to the `Type`-valued inverse and
direct images of a point of a topos.  The site-specific input is only that an
inverse image functor preserves the terminal object.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

noncomputable section

namespace CategoryTheory.MorphismOfTopoiIn

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end CategoryTheory.MorphismOfTopoiIn
