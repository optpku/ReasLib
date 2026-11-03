/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import ReasLib.RingTheory.Ideal.Quotient.ReducedCover

/-!
# Ideal multiples in quotients of projective modules

The quotient map by `J • ⊤` restricts to the multiple `I • ⊤`. For a projective module this
restriction is bijective when `I` and `J` have zero intersection.
-/

@[expose] public section

universe u v

namespace Submodule

variable {A : Type u} [CommRing A]
variable {P : Type v} [AddCommGroup P] [Module A P]

end Submodule
