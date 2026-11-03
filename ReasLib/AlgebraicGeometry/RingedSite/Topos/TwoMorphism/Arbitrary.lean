/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# `2`-morphisms between arbitrary morphisms of ringed topoi

This is the presentation-independent `2`-cell layer for `RingedSite.ToposHom`.  A `2`-cell is
stored as a natural transformation of direct images.  Its compatibility square is formed in
ring-valued sheaves using the canonical lift of that transformation; compatibility after
forgetting to type-valued sheaves is a derived theorem.  The site-functor specialization remains
in `Topos.TwoMorphism.Basic`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uY vY uW vW uZ vZ w

namespace RingedSite.ToposHom

section Whiskering

end Whiskering

-- The direct-image structure-sheaf map is the ring-valued adjunct of the canonical inverse-image
-- map; only the compatibility fields of the `2`-cell structures carry deferred proof debt.

end RingedSite.ToposHom
