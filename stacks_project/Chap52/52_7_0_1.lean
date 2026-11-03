/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalFunctions

@[expose] public section

open CategoryTheory RingedSite.Hom.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace DerivedCompletion

variable {X S : Scheme.{u}}

/- 52.7.0.1: For a quasi-coherent module `F`, derived pushforward carries a derived
completion of `F[0]` with respect to `I.comap f` to a derived completion of `Rf_*F`
with respect to the finite-type quasi-coherent ideal `I`. -/

end DerivedCompletion
end ModuleDerived
end Scheme
end AlgebraicGeometry
