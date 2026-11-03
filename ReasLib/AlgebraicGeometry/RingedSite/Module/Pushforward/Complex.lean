/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward of complexes on ringed sites

Module pushforward acts degreewise on unbounded cochain complexes.  This is the direct-image
counterpart of `RingedSite.Hom.modulePullbackComplex`.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

namespace RingedSite.Hom

namespace modulePushforwardComplex

end modulePushforwardComplex

end RingedSite.Hom
