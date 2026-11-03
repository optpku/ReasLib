/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Complex
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Complex
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback-pushforward adjunction on complexes

The module pullback-pushforward adjunction lifts degreewise to unbounded cochain complexes.  This
file is the shared owner for the lifted adjunction and its Hom equivalence.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

namespace RingedSite.Hom

end RingedSite.Hom
