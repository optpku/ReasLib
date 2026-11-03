/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant.Exact.Descent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Determinant
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FiniteFreeRetract.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants of exact sequences on ringed spaces

This file specializes the choice-free determinant descent API to the opens site of a ringed
space.  A comparison morphism is characterized by the split determinant formula on some cover;
the cover and splittings occur only in this local Prop-valued characterization, while the
candidate global morphism remains explicit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Determinant.Exact

variable {X : RingedSpace.{u}} {S : ShortComplex X.Modules}

namespace IsFormula

end IsFormula

end AlgebraicGeometry.RingedSpace.Determinant.Exact
