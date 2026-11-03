/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Gorenstein.Tor
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ModuleTor

universe u

namespace LinearMap.IsInjectiveHull

/- Lemma 47.21.9 (1): For an injective hull `E` of the residue field of a local
Gorenstein ring of Krull dimension `d`, `Tor⁽i⁾[A](E, IsLocalRing.ResidueField A)`
is zero whenever `i ≠ d`. -/

/- Lemma 47.21.9 (2): For an injective hull `E` of the residue field of a local
Gorenstein ring of Krull dimension `d`, the degree-`d` Tor object is isomorphic to
the residue field. -/

end LinearMap.IsInjectiveHull
