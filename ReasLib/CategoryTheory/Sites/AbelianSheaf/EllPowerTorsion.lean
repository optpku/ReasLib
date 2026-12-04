/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion.Primary

/-!
# Local prime-power torsion in abelian sheaves

This module re-exports `Sheaf.IsLocallyPPowerTorsion`. Every section of a
locally `p`-power torsion sheaf admits a cover on which each restriction is
annihilated by a power of `p`, with the exponent allowed to vary across the
cover. The module also exports local prime-to-characteristic torsion, where
each restriction is annihilated by a nonzero natural number that maps to a
unit in the coefficient field.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Sheaf

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace IsLocallyPPowerTorsion

end IsLocallyPPowerTorsion

end CategoryTheory.Sheaf

end
