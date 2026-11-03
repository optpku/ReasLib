/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ConstantRank

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 49.11.1: for a morphism of schemes `f : Y ⟶ X`, the following are
equivalent: `f` is finite and syntomic; it is finite, flat, and a local complete
intersection; it is finite, flat, locally of finite presentation, and has
local-complete-intersection fibres; locally on the target it is the spectrum of a
quotient of a polynomial ring by as many equations as variables; its derived naive
cotangent complex has Tor-amplitude in `[-1, 0]` in addition to finiteness, flatness,
and local finite presentation; or that complex is perfect of rank zero with the same
Tor-amplitude and the same three properties of `f`. -/

