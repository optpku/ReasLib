/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation.TwoFibreProduct
import StacksCheckRecall

/-!
# Exactness of Inf and T for a 2-fibre product

The canonical six-term sequence for an object of a two-fibre product is exact.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory

universe u

/- Lemma 98.21.6. The canonical six-term sequence of infinitesimal automorphisms
and tangent modules of a two-fibre product is exact. -/

