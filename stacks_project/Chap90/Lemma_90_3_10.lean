/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.EssentialSurjection.Quotient
import StacksCheckRecall

/-!
# Essential surjections modulo squares

A morphism in `C_Λ` is an essential surjection if and only if the induced maps
on quotients by `maximalIdeal ^ 2` and by `relativeDenom` are essential
surjections.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Lemma 90.3.10 (1): essential surjectivity is detected modulo maximal-ideal squares. -/

/- Lemma 90.3.10 (2): essential surjectivity is detected on relative infinitesimal quotients. -/

