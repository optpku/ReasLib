/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Union

/-!
# Lemma 67.14.6

The structure-sheaf Mayer–Vietoris sequence of a scheme-theoretic union of
closed subspaces of an algebraic space, and the corresponding pushout square.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/- Lemma 67.14.6 (1): the structure-sheaf Mayer–Vietoris sequence is short
exact after closed-immersion pushforward to the ambient algebraic space. -/

/- Lemma 67.14.6 (2): the scheme-theoretic union is the pushout over the
scheme-theoretic intersection in algebraic spaces over the base scheme. -/

end AlgebraicGeometry.AlgebraicSpace
