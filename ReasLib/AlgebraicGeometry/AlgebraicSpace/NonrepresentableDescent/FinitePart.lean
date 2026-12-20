/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.FieldTheory.Complex
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-! # A finite origin morphism with a nonrepresentable finite-part sheaf -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent

/-- The origin morphism `Spec(ℂ) ⟶ A¹_ℝ` as a morphism of algebraic spaces over `A¹_ℝ`. -/
def originMorphism : ofOver (originOver ℝ ℂ) ⟶ ofOver (baseAsOver ℝ) :=
  ofOverMap (toBaseAsOver ℝ (originOver ℝ ℂ))

end AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent
