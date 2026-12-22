/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SectionAction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Quasicoherent

/-!
# Small internal Hom for étale modules

Local morphisms are encoded by their values on a small model of the affine étale
charts. The range of this encoding supplies small section modules.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

namespace EtaleSheafHom

-- Local declaration justification (metaprogramming implementation): keep chart and slice
-- restriction implementation names private while exposing their formulas in public definitions.
set_option backward.privateInPublic true in
/-- The affine étale chart represented by an object of the small model. -/
private abbrev chart (U : X.totalᵒᵖ)
    (c : SmallModel.{u} (X.p.obj U.unop).left.AffineEtale) :
    (X.p.obj U.unop).left.Etale :=
  (Scheme.AffineEtale.Spec _).obj ((equivSmallModel _).inverse.obj c)

-- Local declaration justification (metaprogramming implementation): keep chart and slice
-- restriction implementation names private while exposing their formulas in public definitions.

-- Local declaration justification (metaprogramming implementation): keep chart and slice
-- restriction implementation names private while exposing their formulas in public definitions.

-- Local declaration justification (metaprogramming implementation): keep chart and slice
-- restriction implementation names private while exposing their formulas in public definitions.

-- Local declaration justification (metaprogramming implementation): keep chart and slice
-- restriction implementation names private while exposing their formulas in public definitions.

-- Local declaration justification (metaprogramming implementation): keep chart and slice
-- restriction implementation names private while exposing their formulas in public definitions.

-- Local declaration justification (metaprogramming implementation): keep chart and slice
-- restriction implementation names private while exposing their formulas in public definitions.

end EtaleSheafHom

namespace EtaleSheafHom

-- Local declaration justification (metaprogramming implementation): keep chart and slice
-- restriction implementation names private while exposing their formulas in public definitions.

end EtaleSheafHom

end AlgebraicGeometry.GroupoidsOver
