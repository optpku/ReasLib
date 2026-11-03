/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Hom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Glued-Module Functor

This leaf packages the module of compatible local sections as a functor from
principal-open module gluing data to modules over the base ring.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace LocalizedModule.Away.Gluing

variable {R : Type u} [CommRing R]
variable {ι : Type w}
variable {f : ι → R}

end LocalizedModule.Away.Gluing
