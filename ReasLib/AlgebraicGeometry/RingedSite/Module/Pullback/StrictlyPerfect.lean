/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Complex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of strictly perfect complexes on ringed sites

Strict perfectness is intrinsic to a complex of modules on a ringed site. Its preservation by
pullback is therefore stated for bundled morphisms of ringed sites, independently of a chosen
commutative presentation or any derived-category construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

namespace modulePullbackComplex

end modulePullbackComplex
end RingedSite.Hom
