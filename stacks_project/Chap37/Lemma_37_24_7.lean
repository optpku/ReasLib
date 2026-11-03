/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.GenericFiber

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 37.24.7: after restricting a finite-type morphism to an irreducible base to a
nonempty open, there is a finite universal homeomorphism from an integral affine scheme such
that the reduced pullback is flat and finitely presented with geometrically reduced generic
fibre; its map to the restricted source is also finite and a universal homeomorphism. -/

