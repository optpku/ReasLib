/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of complexes along arbitrary morphisms of ringed topoi

The module inverse image attached to `RingedSite.ToposHom` is additive, hence acts degreewise on
unbounded cochain complexes.  The resulting functor is explicit data and does not depend on a
presentation of the morphism by a functor between sites.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom

namespace modulePullbackComplex

end modulePullbackComplex

end RingedSite.ToposHom
