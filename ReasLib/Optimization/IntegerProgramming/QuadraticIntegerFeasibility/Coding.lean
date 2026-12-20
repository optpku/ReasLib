/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.QuadraticIntegerFeasibility
public import Mathlib.Computability.Primrec.List

/-!
# Primitive-recursive coding of quadratic integer systems

Equivalences with products and lists give primitive-recursive codings
for linear terms, quadratic terms, constraints, and complete feasibility
instances. The constructor lemmas show that building these objects from
their raw index, coefficient, and list data is primitive recursive.
-/

@[expose] public section

namespace QuadraticIntegerFeasibility

namespace LinearTerm

/-- A coded linear term is equivalent to its index-coefficient data. -/
def dataEquiv : LinearTerm ≃ ℕ × ℤ where
  toFun := fun term ↦ (term.index, term.coefficient)
  invFun := fun data ↦ LinearTerm.ofData data.1 data.2
  left_inv := fun term ↦ by cases term; rfl
  right_inv := fun data ↦ by cases data; rfl

/-- Primitive-recursive coding of a linear monomial by its index and coefficient. -/
@[implicit_reducible]
def primcodable : Primcodable LinearTerm :=
  @Primcodable.ofEquiv _ _ (@Primcodable.prod ℕ ℤ inferInstance inferInstance) dataEquiv

/-- Constructing a linear term from its raw data is primitive recursive. -/
lemma primrec_ofData : @Primrec (ℕ × ℤ) LinearTerm
    (@Primcodable.prod ℕ ℤ inferInstance inferInstance) primcodable
    (fun data ↦ LinearTerm.ofData data.1 data.2) := by
  exact @Primrec.of_equiv_symm _ (@Primcodable.prod ℕ ℤ inferInstance inferInstance) _ dataEquiv

end LinearTerm

namespace QuadraticTerm

/-- A quadratic monomial is equivalent to its two indices and coefficient. -/
def dataEquiv : QuadraticTerm ≃ ℕ × (ℕ × ℤ) where
  toFun := fun term ↦ (term.leftIndex, (term.rightIndex, term.coefficient))
  invFun := fun data ↦ QuadraticTerm.ofData data.1 data.2.1 data.2.2
  left_inv := fun term ↦ by cases term; rfl
  right_inv := fun data ↦ by cases data; rfl

/-- Primitive-recursive coding of a quadratic monomial by its two indices and coefficient. -/
@[implicit_reducible]
def primcodable : Primcodable QuadraticTerm :=
  @Primcodable.ofEquiv _ _
    (@Primcodable.prod ℕ (ℕ × ℤ) inferInstance
      (@Primcodable.prod ℕ ℤ inferInstance inferInstance)) dataEquiv

end QuadraticTerm

namespace Constraint

/-- A coded constraint is equivalent to its constant and its lists of linear and quadratic terms. -/
def dataEquiv : Constraint ≃ ℤ × (List LinearTerm × List QuadraticTerm) where
  toFun := fun constraint ↦
    (constraint.constant, (constraint.linearTerms, constraint.quadraticTerms))
  invFun := fun data ↦ Constraint.ofData data.1 data.2.1 data.2.2
  left_inv := fun constraint ↦ by cases constraint; rfl
  right_inv := fun data ↦ by cases data; rfl

/-- Primitive-recursive coding of a constraint by its constant and ordered lists of monomials. -/
@[implicit_reducible]
def primcodable : Primcodable Constraint :=
  @Primcodable.ofEquiv _ _
    (@Primcodable.prod ℤ (List LinearTerm × List QuadraticTerm) inferInstance
      (@Primcodable.prod (List LinearTerm) (List QuadraticTerm)
        (@Primcodable.list LinearTerm LinearTerm.primcodable)
        (@Primcodable.list QuadraticTerm QuadraticTerm.primcodable))) dataEquiv

/-- Constructing a constraint from its raw data is primitive recursive. -/
lemma primrec_ofData : @Primrec (ℤ × (List LinearTerm × List QuadraticTerm)) Constraint
    (@Primcodable.prod ℤ (List LinearTerm × List QuadraticTerm) inferInstance
      (@Primcodable.prod (List LinearTerm) (List QuadraticTerm)
        (@Primcodable.list LinearTerm LinearTerm.primcodable)
        (@Primcodable.list QuadraticTerm QuadraticTerm.primcodable))) primcodable fun data ↦
    Constraint.ofData data.1 data.2.1 data.2.2 := by
  exact @Primrec.of_equiv_symm _
    (@Primcodable.prod ℤ (List LinearTerm × List QuadraticTerm) inferInstance
      (@Primcodable.prod (List LinearTerm) (List QuadraticTerm)
        (@Primcodable.list LinearTerm LinearTerm.primcodable)
        (@Primcodable.list QuadraticTerm QuadraticTerm.primcodable))) _ dataEquiv

end Constraint

namespace Code

/-- A feasibility code is equivalent to its variable count and constraint list. -/
def dataEquiv : Code ≃ ℕ × List Constraint where
  toFun := fun code ↦ (code.variableCount, code.constraints)
  invFun := fun data ↦ Code.ofData data.1 data.2
  left_inv := fun code ↦ by cases code; rfl
  right_inv := fun data ↦ by cases data; rfl

/-- Primitive-recursive coding of a feasibility code by its variable count and constraint list. -/
@[implicit_reducible]
def primcodable : Primcodable Code :=
  @Primcodable.ofEquiv _ _ (@Primcodable.prod ℕ (List Constraint) inferInstance
      (@Primcodable.list Constraint Constraint.primcodable)) dataEquiv

/-- Constructing a feasibility code from raw data is primitive recursive. -/
lemma primrec_ofData : @Primrec (ℕ × List Constraint) Code
    (@Primcodable.prod ℕ (List Constraint) inferInstance
      (@Primcodable.list Constraint Constraint.primcodable)) primcodable fun data ↦
    Code.ofData data.1 data.2 := by
  exact @Primrec.of_equiv_symm _
    (@Primcodable.prod ℕ (List Constraint) inferInstance
      (@Primcodable.list Constraint Constraint.primcodable)) _ dataEquiv

end Code

end QuadraticIntegerFeasibility
