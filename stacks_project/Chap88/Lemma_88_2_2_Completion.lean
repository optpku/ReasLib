/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.Noetherian

/-!
# Completions of finite type algebras in C'

The `I`-adic completion of a finite type algebra over a Noetherian ring lies
in `C'`.
-/

@[expose] public section

universe u

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

