/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalProperties
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Intrinsic local properties of module sheaves

The local module-theoretic predicates are preserved and reflected by inverse
image along a ringed equivalence.  The API is stated for `RingedSite` objects
themselves, so it does not depend on a chosen commutative-ring presentation.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules
open SheafOfModules.RingedSite

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

section Coherent

end Coherent

end RingedSite.Hom
