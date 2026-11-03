/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finitely presented modules on a ringed point

The equivalence between modules over `R` and module sheaves on `RingedPoint.of R` preserves and
reflects finite presentation.  This is the point-level owner used by associated-sheaf
constructions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedPoint.Module

variable (R : Type u) [CommRing R]

end AlgebraicGeometry.RingedPoint.Module
