/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.ContractionPicard
public import stacks_project.Chap54.Lemma_54_16_5
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.IsExceptionalCurveFirstKind

variable {X X' : Scheme.{u}} [IsNoetherian X]
variable (E : X.IdealSheafData) 
variable (b : X ⟶ X') (x : closedPoints X') 
variable   (n : ℤ)

/- Remark 54.16.6 (1): contraction of an exceptional curve identifies `PicardGroup X` with
`PicardGroup X' × ℤ`. -/

/- Remark 54.16.6 (2): a Picard class `a` corresponds to `(a', n)` precisely when
`a = b^*a' + [𝒪_X(-nE)]`. -/

/- Remark 54.16.6 (3): the first coordinate of a class `a` is represented by
`b_* (repr(a)(degree E a · E))`. In particular, the first-coordinate assignment is a group
homomorphism. -/

end AlgebraicGeometry.IsExceptionalCurveFirstKind
