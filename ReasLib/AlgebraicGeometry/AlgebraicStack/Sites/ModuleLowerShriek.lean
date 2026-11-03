/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed

/-!
# Module lower shriek along lisse-étale and flat-fppf inclusions

Restriction of modules along the lisse-étale and flat-fppf inclusions of an
algebraic stack admits a left adjoint, the specialization of the continuous and
cocontinuous module lower shriek. The forgetful mate compares this adjoint with
abelian lower shriek, and the unit encodes `g^* g_! = id`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open RingedSite.Cocontinuous

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace lisseEtaleModuleLowerShriek

end lisseEtaleModuleLowerShriek

namespace flatFppfModuleLowerShriek

end flatFppfModuleLowerShriek

end AlgebraicGeometry.AlgebraicStack
