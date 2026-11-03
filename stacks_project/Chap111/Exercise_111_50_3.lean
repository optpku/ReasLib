/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Etale.SquarePresentation
import StacksCheckRecall

universe u v w

@[expose] public section

open MvPolynomial

/- Exercise 111.50.3: a square polynomial quotient with invertible Jacobian
determinant has a unique lift along each square-zero surjection of algebras. -/

