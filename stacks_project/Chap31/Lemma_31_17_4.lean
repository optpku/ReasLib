/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.Ample
import StacksCheckRecall

/-!
# Lemma 31.17.4

Descent of an ample invertible module along a finite morphism admitting a norm.

@stack 0BD0
-/

@[expose] public section

universe u

/- Lemma 31.17.4: let `π : X ⟶ Y` be a finite morphism of schemes. If `X` admits an ample
invertible module and `π` admits a norm of degree `d`, then `Y` admits an ample invertible
module. -/

