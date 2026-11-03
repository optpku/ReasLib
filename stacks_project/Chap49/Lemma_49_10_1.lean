/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ConstantRank

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 49.10.1: for a morphism of schemes `f : Y ⟶ X`, the following are
equivalent: `f` is locally quasi-finite and syntomic; it is locally quasi-finite,
flat, and a local complete intersection; it is locally quasi-finite, flat, locally
of finite presentation, and has local-complete-intersection fibres; it admits at
every source point a localized polynomial presentation with equally many variables
and equations; it admits there a polynomial quotient presentation with equally many
variables and equations; its derived naive cotangent complex has Tor-amplitude in
`[-1, 0]` in addition to local quasi-finiteness, flatness, and local finite
presentation; or that complex is perfect of rank zero with the same Tor-amplitude,
while `f` is flat and locally of finite presentation. -/

