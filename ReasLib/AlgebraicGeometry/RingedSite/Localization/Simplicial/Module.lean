/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.Exactness
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Small

/-!
# Modules on the total localization of a simplicial family

The canonical augmentation and fiber morphisms are flat. Coefficient transport
identifies the fiber module restriction and its left adjoint, which is exact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w z

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily (OverSite     overMap)

-- Local declaration justification (metaprogramming implementation): Export this
-- private proof law for the Prop-valued fields of an exposed construction.

-- Local declaration justification (metaprogramming implementation): Export this
-- private proof law for the Prop-valued fields of an exposed construction.

-- Local declaration justification (metaprogramming implementation): The exposed
-- composite adjunction uses private coefficient laws only as proof arguments.

end RingedSite.Localization.AtSimplicialSR
