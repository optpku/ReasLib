/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation

/-!
# Algebraic-space covering criteria for quasi-DM morphisms

A morphism of algebraic stacks is quasi-DM precisely when its pullbacks along
algebraic spaces admit surjective, flat, locally of finite presentation,
locally quasi-finite algebraic-space covers. Equivalently, such a cover exists
after one fppf algebraic-space cover of the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace existsLocallyQuasiFiniteFlatSpaceCover

end existsLocallyQuasiFiniteFlatSpaceCover

namespace QuasiDM

namespace existsCoverOnPullbacks

end existsCoverOnPullbacks

namespace existsCoverOverFppf

end existsCoverOverFppf

end QuasiDM

end AlgebraicGeometry.AlgebraicStack
