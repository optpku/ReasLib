/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigSmooth
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleCover

/-!
# Affine étale locality of rig-smooth morphisms
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace RigSmooth

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}

namespace etaleAffineLocally

end etaleAffineLocally

namespace existsCoverOnTarget

end existsCoverOnTarget

namespace existsCoverOnSource

end existsCoverOnSource

end RigSmooth

end AlgebraicGeometry.FormalAlgebraicSpace
