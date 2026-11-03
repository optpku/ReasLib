/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.AlgebraicGeometry.RingedSite.Topos
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying structure sheaves of ringed sites

This leaf owns the coefficient-forgetful view of a ringed site's structure sheaf.  It sits below
arbitrary ringed-topos morphisms and ringed-site `2`-morphisms so both APIs can reuse the same
object without a dependency between those layers.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

-- The sheaf itself is a direct coefficient-forgetful view; the maps only add equality and
-- adjunction coherence to the explicit structure-sheaf map.

end RingedSite.Hom
