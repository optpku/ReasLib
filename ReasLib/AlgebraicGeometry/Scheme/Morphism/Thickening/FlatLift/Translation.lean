/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.FlatLift
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Torsor

/-!
# Translation of a flat first-order scheme lift by an Ext¹ class

Given a flat lift `L` and a class `ξ` in `Ext¹(NL[X/S], f^* 𝒞_{S/S'})`, the
pushout translate of the associated ringed-space solution is rebundled as a scheme
with the same sheafed space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Thickening
open AlgebraicGeometry.RingedSpace.Thickening (Solution)
open scoped AlgebraicGeometry DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Thickening
namespace FlatLift

variable {S S' X : Scheme.{u}}
variable {t : S ⟶ S'} [IsFirstOrderThickening t] {f : X ⟶ S} [Flat f]

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): this dependent public construction
-- needs its private implementation certificates available during elaboration.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): this dependent public construction
-- needs its private implementation certificates available during elaboration.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): this dependent public construction
-- needs its private implementation certificates available during elaboration.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): this dependent public construction
-- needs its private implementation certificates available during elaboration.

end FlatLift
end AlgebraicGeometry.Scheme.Thickening
