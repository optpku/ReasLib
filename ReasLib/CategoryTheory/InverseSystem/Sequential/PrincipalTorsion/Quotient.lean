/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.CategoryTheory.InverseSystem.Sequential.PrincipalTorsion.Power
public import ReasLib.CategoryTheory.Linear.PrincipalPower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quotient presentations of principal torsion systems

The quotient condition in the principal-torsion characterization is represented by a shifted
inverse system isomorphism
`F.shift 1 ≅ quotientSystem r M`, where the latter has stage `n` equal to
`coker (r^(n+1) : M ⟶ M)`.  This keeps the one-based source indexing out of the canonical
quotient construction while exposing the stagewise row API through `PrincipalPower`. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w u' v'

namespace CategoryTheory.SequentialInverseSystem.PrincipalTorsion

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasCokernels C]

section Abelian

variable {R : Type w} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

end Abelian

end CategoryTheory.SequentialInverseSystem.PrincipalTorsion
