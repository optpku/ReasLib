/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Étale morphisms and thickenings

This module re-exports étale morphisms, pullback in over categories, and
thickenings of schemes. It includes surjective closed immersions, their
finite-order variants defined by nilpotence of the defining ideal sheaf, and
the categories of thickenings of schemes, including over a fixed base.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Etale

end AlgebraicGeometry.Etale
