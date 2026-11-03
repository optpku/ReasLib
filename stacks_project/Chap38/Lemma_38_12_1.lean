/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flatness.FiberBasis.AtPrime
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CommRingCat

universe u v z

/- Lemma 38.12.1 (1): for a prime `q` of a finitely presented flat `R`-algebra `S` lying over
`p`, and the extended prime `P = pS`, a finitely presented `S`-module admits a finite free map
that is an isomorphism on the fibre at `P`. -/

/- Lemma 38.12.1 (2): for any finite free map inducing an isomorphism on the fibre at the
extended prime `P = pS`, flatness of `N` at `q` is equivalent to the principal-neighbourhood,
base-prime, injective, and local-isomorphism criteria, each with the stated flat cokernel. -/

