/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.CategoryTheory.Filtration.Indexed

/-!
# Cartier-rank filtrations of scheme modules

This module packages paired locally finite filtrations whose corresponding
graded pieces come from finite locally free modules on a common sequence of
effective Cartier divisors.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ModuleRestriction ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {E : X.Modules}

namespace CartierRankFiltrations

end CartierRankFiltrations

end AlgebraicGeometry.Scheme.Modules
