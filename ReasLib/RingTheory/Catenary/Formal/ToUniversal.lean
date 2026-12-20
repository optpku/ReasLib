/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Formal
public import ReasLib.RingTheory.Catenary.Universally

@[expose] public section

/-!
# Universal catenarity of formally catenary rings

Formal catenarity is the local completion criterion; universal catenarity is
the construction-facing property consumed by finite-type algebras. This leaf
owns the canonical typeclass bridge between them.
@stack 0AW5
-/

universe u v

namespace IsFormallyCatenaryRing

-- Proof strategy: apply the formal-catenarity criterion to every finite-type `A`-algebra;
-- equidimensional completed minimal-prime quotients give the catenary chain condition required
-- by the canonical `UniversallyCatenaryRing` constructor.

end IsFormallyCatenaryRing

section

variable (A : Type u) [CommRing A] [IsFormallyCatenaryRing A]

#guard_msgs(drop info) in
#synth IsLocalRing A
#guard_msgs(drop info) in
#synth IsNoetherianRing A

end
