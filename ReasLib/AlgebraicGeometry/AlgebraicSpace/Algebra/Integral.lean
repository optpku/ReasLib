/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.FiniteTypeGeneration
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Finite

/-!
# Integral quasi-coherent algebras on algebraic spaces

If `X` is a quasi-compact quasi-separated algebraic space over a scheme `S` and `A` is an
integral quasi-coherent `𝒪_X`-algebra, then `A` is the directed colimit of its finite
quasi-coherent subalgebras, and `A` is a directed colimit of finite and finitely presented
`𝒪_X`-algebras.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

end AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder
