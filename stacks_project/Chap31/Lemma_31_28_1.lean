/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.FlatDescent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/-!
# Lemma 31.28.1 canonical check

Flat descent of an invertible module trivial on the generic fiber is owned by
the scheme-morphism Picard API.
-/

/- Lemma 31.28.1: an invertible module on the source of a flat morphism of
locally Noetherian schemes descends from an integral normal target when every
fiber is integral, the morphism is quasi-compact or locally of finite type,
and the module is trivial on the generic fiber. -/

