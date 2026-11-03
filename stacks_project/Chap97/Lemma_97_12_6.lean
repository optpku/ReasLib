/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Representable
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 97.12.6: Let `F : 𝒳 ⟶ 𝒴` and `G : 𝒳' ⟶ 𝒳` be 1-morphisms of stacks
in groupoids over `(Sch/S)_fppf`. If `G` is representable by algebraic spaces,
then the 1-morphism `H_d(𝒳'/𝒴) ⟶ H_d(𝒳/𝒴)` is representable by algebraic
spaces.

The source uses positive degree. The established finite Hilbert construction
and the argument using finite local freeness also cover degree zero, so the
shared statement allows every natural degree. -/

