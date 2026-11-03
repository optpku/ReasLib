/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigEtale
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleCover

/-!
# Local tests of rig-étaleness for locally Noetherian formal algebraic spaces
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace RigEtale

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}

namespace etaleAffineLocally

end etaleAffineLocally

namespace existsCoverOnTarget

end existsCoverOnTarget

namespace existsCoverOnSource

end existsCoverOnSource

end RigEtale

end AlgebraicGeometry.FormalAlgebraicSpace
