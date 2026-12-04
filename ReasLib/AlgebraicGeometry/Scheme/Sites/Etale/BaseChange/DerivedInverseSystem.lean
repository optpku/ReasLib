/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CartesianSystem
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Map

/-!
# Étale base change for directed inverse systems

This module re-exports directed inverse systems of cartesian squares of schemes and the
associated pullbacks of sheaves along transition maps and limit projections. It collects
these with the small étale derived-category and base-change interfaces and the standard
t-structure on the derived category.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (C : InverseSystemCartesianSquare I)

end AlgebraicGeometry.Scheme.Etale.BaseChange

end
