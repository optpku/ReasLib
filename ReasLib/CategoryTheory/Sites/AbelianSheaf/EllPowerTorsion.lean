/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion.Primary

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
