/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Transport
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication by a cycle in a chain DGA

A degree-zero cycle acts on the underlying chain complex by right multiplication.  This file
owns that chain map independently of commutativity; comparison with left multiplication on
homology is stated only under strict graded commutativity.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u v

namespace ChainDGAlgebra.Cycle

variable {R : Type u} [CommRing R]

/-- Right multiplication by a degree-zero element on the degree-`n` component of a chain DGA. -/
def rightMulApp (A : ChainDGAlgebra.{u, v} R) (z : A.X 0) (n : ℤ) :
    A.X n →ₗ[R] A.X n :=
  _root_.ModuleCat.castLinearMap (congrArg A.X (add_zero n)) <|
    (A.mul n 0).flip z

/-- The canonical zeroth-homology class represented by a bundled degree-zero cycle. -/
@[stacks 0GZ6 "homology class of a degree-zero cycle"]
def homologyClass (A : ChainDGAlgebra.{u, v} R) (z : A.cycles 0) :
    A.homologyPiece 0 :=
  A.homologyπ 0 z

end ChainDGAlgebra.Cycle
