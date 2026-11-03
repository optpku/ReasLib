/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Graded.Functor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.SymmetricPower.Graded
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of the graded symmetric algebra on a ringed space

This facade specializes the topology-independent graded symmetric algebra functor. The underlying
graded algebra remains available from the narrower `SymmetricPower.Graded` facade.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.SymmetricPower

end AlgebraicGeometry.RingedSpace.SymmetricPower
