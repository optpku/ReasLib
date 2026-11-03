/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Geometrically
import StacksCheckRecall

/-!
# Lemma 72.14.2

A decent algebraic space over a field is geometrically integral if and only if it is
both geometrically reduced and geometrically irreducible.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory CommRingCat

universe u

/- The reverse implication from geometric reducedness and irreducibility to geometric
integrality is available as a canonical instance. -/

/- Lemma 72.14.2: let `k` be a field and let `X` be a decent algebraic space over `k`.
Then `X` is geometrically integral over `k` if and only if it is both geometrically
reduced and geometrically irreducible over `k`. -/

