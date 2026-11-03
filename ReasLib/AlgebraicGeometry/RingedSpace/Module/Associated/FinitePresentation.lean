/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.FinitePresentation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite presentations and associated module sheaves

Associated module sheaves preserve finite presentation.  Since the associated-module functor
preserves filtered colimits, it also carries filtered presentations by finitely presented modules
to filtered presentations by finitely presented module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

end AlgebraicGeometry.RingedSpace.Module.Associated
