/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Finitely presented modules over inverse limits of schemes

Finitely presented modules, their morphisms, and equality of their morphisms descend along
directed inverse limits of quasi-compact, quasi-separated schemes with affine transition maps.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Limit.FinitePresentation

end AlgebraicGeometry.Scheme.Modules.Limit.FinitePresentation
