/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.Equidimensional
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent of equidimensional relative cycles along flat pullbacks

Equidimensionality of a relative cycle can be checked after flat pullback along
a jointly surjective family of morphisms of fixed relative dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Hom.CyclesOnFibers
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.RelativeCycle

end AlgebraicGeometry.RelativeCycle
