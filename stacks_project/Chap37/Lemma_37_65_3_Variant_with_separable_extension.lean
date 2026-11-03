/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.ReducedFiber.Separable
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

/- Lemma 37.65.3 (Variant with separable extension): if `A` is a Nagata Dedekind domain,
`X` is flat and of finite type over `Spec(A)`, and the residue field at every generic point
of the generic fibre is separable over `FractionRing A`, then the finite extension used for
the normalized base change can be chosen separable while retaining smoothness in codimension
zero. -/

