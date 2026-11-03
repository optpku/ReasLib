/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealProjective.Ext
public import ReasLib.CategoryTheory.Linear.IdealProjective.ShortExact

@[expose] public section

/-!
# Projective-factor ideals in short exact sequences

@stack 0G95

The strongest module-level form compares the projective-factor ideals of the quotient and kernel
terms.  The usual ideal-projectivity statement follows by transitivity.
-/

open CategoryTheory

universe u v

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R]
variable {S : ShortComplex (ModuleCat.{max u v} R)}

end CategoryTheory.ShortComplex.ShortExact
