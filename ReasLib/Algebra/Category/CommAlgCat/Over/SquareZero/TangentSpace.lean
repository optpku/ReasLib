/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.DualNumber
public import ReasLib.Algebra.Category.CommAlgCat.Over.SquareZero.Evaluation

/-!
# Tangent spaces of set-valued functors on square-zero extensions

The dual-number algebra is the rank-one square-zero extension. The tangent space
of a set-valued functor with singleton value at the base algebra is its value at
this dual-number object.
-/

@[expose] public section

open CategoryTheory
open scoped DualNumber

universe u

namespace TrivSqZeroExt

section

variable (S R : Type u) [CommRing S] [CommRing R] [Algebra S R]

/-- The dual-number object `R[ε]` of `S`-Alg/`R` is the trivial square-zero
extension of the finite `R`-module `R`. -/
def dualNumberOver : Over (CommAlgCat.of S R) :=
  (fgOverFunctor S R).obj (FGModuleCat.of R R)

variable {S R}
variable (P : ObjectProperty (Over (CommAlgCat.of S R)))
variable [P.ContainsFGTrivSqZeroExt]

/-- The dual-number object `R[ε]` belongs to a full subcategory of `S`-Alg/`R`
containing the square-zero extensions of all finitely generated `R`-modules. -/
def dualNumberObj : P.FullSubcategory :=
  (fgLift P).obj (FGModuleCat.of R R)

end

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
variable {P : ObjectProperty (Over (CommAlgCat.of S R))}
variable [P.IsClosedUnderIsomorphisms] [P.ContainsFGTrivSqZeroExt]
variable (F : P.FullSubcategory ⥤ Type u)

end TrivSqZeroExt
