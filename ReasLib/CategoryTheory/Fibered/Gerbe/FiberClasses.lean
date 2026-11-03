/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Gerbe.Basic

/-!
# Gerbes and fiberwise isomorphism classes

For a projection already known to be a stack in groupoids, the two local gerbe conditions say
precisely that its presheaf of fiberwise isomorphism classes is locally terminal.  This
formulation does not expose the default cleavage used by the coverwise source definition.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]
variable {J : GrothendieckTopology C} {p : S ⥤ C}

namespace IsGerbe.FiberClasses

end IsGerbe.FiberClasses

end CategoryTheory
