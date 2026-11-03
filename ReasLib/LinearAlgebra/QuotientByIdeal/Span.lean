/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.QuotientByIdeal.QuotientRing

/-!
# Spans in ideal quotients

This leaf records the canonical relation between an `R`-span in a module and
the corresponding span over `R ⧸ I`.  It keeps quotient-span reasoning
independent of any finite-family or localization argument.

@stack 0GLX
-/

@[expose] public section

universe u v

namespace Submodule

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Submodule
