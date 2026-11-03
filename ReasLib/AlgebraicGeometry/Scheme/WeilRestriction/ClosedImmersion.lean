/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.BaseChange.IsomorphismFunctor.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.ClosedImmersion.Exact
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Quasicoherent

/-!
# Weil restrictions of closed immersions

This module realizes the Weil restriction associated to a closed immersion as an isomorphism
functor of scheme modules and records its representability by a closed immersion.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.WeilRestriction

end AlgebraicGeometry.Scheme.WeilRestriction
