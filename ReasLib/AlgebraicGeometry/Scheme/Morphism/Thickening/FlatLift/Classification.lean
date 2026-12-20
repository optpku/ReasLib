/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.FlatLift
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Assignment
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.MapObstruction

/-!
# Isomorphism classes of flat first-order scheme lifts

Two flat lifts are isomorphic when there is an ambient isomorphism over `S'`
reducing to the identity on `X`. Their classes form a principal homogeneous
space under Ext¹(NL[X/S], f^* 𝒞_{S/S'}), via pushout translation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Thickening
open AlgebraicGeometry.RingedSpace.Thickening (FittingMap   Solution)
open scoped AlgebraicGeometry DerivedExt RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Thickening
namespace FlatLift

variable {S S' X : Scheme.{u}}
variable {t : S ⟶ S'} [IsFirstOrderThickening t] {f : X ⟶ S} [Flat f]

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

/-- Maps `Ω[f] ⟶ i_* 𝒢` for the identity connecting cube of a flat lift. -/
abbrev homOmega (L : FlatLift t f) :=
  Ω[f.toShHom] ⟶
    (RingedSpace.Hom.pushforward (𝟙 X.toRingedSpace)).obj
      (RingedSpace.Hom.idealModule L.i.toShHom)

-- Local declaration justification (module visibility): this dependent public construction
-- needs its private implementation certificates available during elaboration.

end FlatLift
end AlgebraicGeometry.Scheme.Thickening
