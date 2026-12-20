/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.DoubleComplex.Functor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite support on total-complex fibres

This leaf isolates the only support hypothesis needed to replace a coproduct indexed by a total
degree with a finite coproduct.  It is shape-polymorphic: the cohomological antidiagonal predicate
used by spectral sequences is a specialization in `DoubleComplex.TotalSupport`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe u v u' v' w₁ w₂ w

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I : Type w}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c : ComplexShape I}
variable [TotalComplexShape c₁ c₂ c]

namespace Total.Support

/-- Every fibre of the total-degree map contains only finitely many nonzero bidegrees.

The predicate records pairs of indices rather than choosing a section of the total-degree map.
This makes it applicable to arbitrary complex shapes, including shapes where a total degree does
not determine one coordinate from the other.
-/
@[stacks 0132 "finite support on total-complex fibres"]
def Finite (K : HomologicalComplex₂ C c₁ c₂) : Prop :=
  ∀ n : I,
    {ij : I₁ × I₂ |
      ComplexShape.π c₁ c₂ c ij = n ∧ ¬ IsZero ((K.X ij.1).X ij.2)}.Finite

namespace Finite

variable {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]

end Finite

section Totalization

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I : Type w}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c : ComplexShape I}
variable [TotalComplexShape c₁ c₂ c]

end Totalization

namespace Finite

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I : Type w}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c : ComplexShape I}
variable [TotalComplexShape c₁ c₂ c]

end Finite

end Total.Support

end HomologicalComplex₂
