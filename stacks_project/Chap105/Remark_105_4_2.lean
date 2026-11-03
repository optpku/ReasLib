/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.DiagonalBaseChange.Comparison.OverBase
public import ReasLib.AlgebraicGeometry.EllipticCurve.Moduli
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry EllipticCurve
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.ProductSlice

universe u

variable (S S' : Over Moduli.specInt.{u})
  (E : Over S.left) (zero : S.left ⟶ E.left)
  (E' : Over S'.left) (zero' : S'.left ⟶ E'.left)

/- 072N::statement_repair::1 (1): the fibre product of the classifying morphisms of two
elliptic curves is the base change of the diagonal of their moduli stack along
the product of their base schemes. -/

/- 072N::statement_repair::1 (2): representability of the fibre product of two elliptic-curve
classifying morphisms is equivalent to representability of the corresponding
base change of the diagonal of the moduli stack of elliptic curves. -/

