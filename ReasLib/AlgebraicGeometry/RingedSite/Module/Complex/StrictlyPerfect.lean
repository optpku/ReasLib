/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Retract
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic

@[expose] public section

/-!
# Strictly perfect complexes on ringed sites

This module specializes the general strictly-perfect complex API for module sheaves to bundled
ringed sites, and provides the corresponding site-presented bridge for a commutative ring sheaf.
-/

open CategoryTheory

noncomputable section

universe u v w

namespace RingedSite
namespace CochainComplex

section

variable [UnivLE.{max u v, w}]

namespace StrictlyPerfect

end StrictlyPerfect

end

section

variable [UnivLE.{max u v, w}]

end

end CochainComplex
end RingedSite
