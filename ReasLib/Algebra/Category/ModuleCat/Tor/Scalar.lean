/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Tor.Exact

/-!
# Scalar actions on `Tor`

This leaf separates compatibility of module scalar multiplication with the
derived `Tor` functor from the exact-sequence consequences that use it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.ModuleCat.Tor

variable {R : Type u} [CommRing R]

end CategoryTheory.ModuleCat.Tor
