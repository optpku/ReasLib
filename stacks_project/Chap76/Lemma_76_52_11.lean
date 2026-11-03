/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Pushforward.PseudoCoherentDual
import StacksCheckRecall

/-!
# Dual of a relatively perfect internal Hom after derived pushforward

Along a proper, flat, finitely presented morphism of algebraic spaces with
quasi-compact quasi-separated target, the derived pushforward of the internal
Hom from a pseudo-coherent complex to a relatively perfect complex is the
internal Hom of a pseudo-coherent complex into the structure sheaf, and the
same complex remains valid after every cartesian base change.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

/- Lemma 76.52.11: the pushforward of derived sheaf Hom from a pseudo-coherent
complex to a relatively perfect complex is a pseudo-coherent dual, compatibly
with arbitrary cartesian base change using the same complex on the target. -/

