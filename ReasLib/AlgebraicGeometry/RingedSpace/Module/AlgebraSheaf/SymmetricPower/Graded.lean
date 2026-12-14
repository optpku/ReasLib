/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Graded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Multiplication
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.SymmetricPower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded symmetric algebra on a ringed space

This facade packages the homogeneous symmetric powers and their multiplication as an ordinarily
commutative graded algebra sheaf. Consumers needing only fixed degrees or multiplication can import
the corresponding narrower owner.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.SymmetricPower

end AlgebraicGeometry.RingedSpace.SymmetricPower
