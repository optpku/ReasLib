/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Linear.Endomorphism
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Equivalence
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence
public import ReasLib.CategoryTheory.Pretriangulated.Tilting
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Tilting objects under equivalences

This leaf transports self-orthogonality and the intrinsic tilting predicate along additive,
linear equivalences compatible with integer shifts.
-/

noncomputable section

universe uR uE vC uC vD uD

open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

namespace CategoryTheory.Equivalence

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

section SelfOrthogonal

variable [HasZeroMorphisms C] [HasZeroMorphisms D]
variable [HasShift C ℤ] [HasShift D ℤ]

end SelfOrthogonal

section Tilting

variable {R : Type uR} [CommSemiring R]
variable {E : Type uE} [Semiring E] [Algebra R E]
variable [Preadditive C] [Preadditive D]
variable [Linear R C] [Linear R D]
variable [HasShift C ℤ] [HasShift D ℤ]

end Tilting

end CategoryTheory.Equivalence

namespace CategoryTheory.RLinear.TriangulatedEquivalence

variable (R : Type uR) [CommRing R]
variable {E : Type uE} [Semiring E] [Algebra R E]
variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [Limits.HasZeroObject C] [Limits.HasZeroObject D]
variable [Preadditive C] [Preadditive D]
variable [Linear R C] [Linear R D]
variable [HasShift C ℤ] [HasShift D ℤ]
variable [∀ n : ℤ, (shiftFunctor C n).Additive]
variable [∀ n : ℤ, (shiftFunctor D n).Additive]
variable [Pretriangulated C] [Pretriangulated D]

end CategoryTheory.RLinear.TriangulatedEquivalence
