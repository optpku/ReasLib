/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Diagonal

/-!
# Diagonal equalizers of contraction triples

The canonical algebraic and formal equalizers, their geometric properties,
and the solution representing the diagonal fiber.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty TopologicalSpace TypeCat
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.Scheme.Over
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization
open AlgebraicGeometry.AlgebraicSpace.ContractionSituation

noncomputable section

universe u

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]
variable  {V : Over S}
  [AlgebraicGeometry.IsLocallyNoetherian V.left]

variable (E : AlgebraicSpace V.left) 

/- Remark 98.27.7
A solution of the equalizer contraction situation represents the diagonal fiber
on locally Noetherian schemes over the test scheme. -/

