/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ProjectionFormula.Finite
public import ReasLib.CategoryTheory.Homology.DoubleComplex.MapTotal

/-! # The unbounded derived projection formula for finite morphisms -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open RingedSite.NativeDerived.CellTensor

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleDerived.ProjectionFormula

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (π : X ⟶ Y) [IsFinite π]
variable {A : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
  {B : Sheaf (smallEtaleTopology Y) CommRingCat.{u}}

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): the exposed construction
-- uses private component maps and their Prop-valued compatibility laws under module visibility.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): the exposed construction
-- uses private component maps and their Prop-valued compatibility laws under module visibility.

-- The three computation isomorphisms require unfolding nested tensor totalizations.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): retain a private name
-- while exporting this component for the exposed totalized construction.

-- Local declaration justification (metaprogramming implementation): the exposed construction
-- uses private component maps and their Prop-valued compatibility laws under module visibility.

-- Local declaration justification (metaprogramming implementation): the exposed construction
-- uses private component maps and their Prop-valued compatibility laws under module visibility.

end AlgebraicGeometry.AlgebraicSpace.EtaleDerived.ProjectionFormula

namespace AlgebraicGeometry.AlgebraicSpace.EtaleDerived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (π : X ⟶ Y) [IsFinite π]
variable {A : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
  {B : Sheaf (smallEtaleTopology Y) CommRingCat.{u}}

end AlgebraicGeometry.AlgebraicSpace.EtaleDerived

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
