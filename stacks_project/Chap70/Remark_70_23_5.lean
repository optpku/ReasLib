/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FiniteTypeApproximation.Equivalence
import StacksCheckRecall

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

/- Remark 70.23.5: quasi-separated finite-type algebraic spaces over a directed
limit of Noetherian algebraic spaces with affine transitions are equivalent to
admissible approximation systems with comparison morphisms modulo eventual equality. -/

-- The identity-induced comparisons between two descriptions become mutually inverse.

