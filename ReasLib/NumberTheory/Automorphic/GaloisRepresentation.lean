/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.IntermediateField
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Frobenius
public import ReasLib.NumberTheory.Automorphic.CuspForm
public import ReasLib.NumberTheory.Automorphic.Eigenform
public import ReasLib.NumberTheory.Automorphic.Hecke
public import ReasLib.RepresentationTheory.Matrix

/-!
# The unit condition on Hecke eigenvalues

For an eigenform over the algebraic closure of the ℓ-adic numbers,
`Eigenform.u_mem_integer` expresses the condition that the multiplicative
valuation of its `U)-eigenvalue at each closed point is exactly one.
`Eigenform.u_mem_integer_iff` gives the pointwise form of this condition.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open CategoryTheory Matrix TopologicalSpace
universe u v
namespace AlgebraicGeometry.SchemeOverField
section
variable {k : Type u} [Field k]
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable (X : SchemeOverField k)
variable (xbar : GeometricPoint X.left)

/-- The `U` eigenvalues have valuation exactly one in `PadicAlgCl ℓ`. -/
def Eigenform.u_mem_integer (f : Eigenform X (PadicAlgCl ℓ)) : Prop :=
  ∀ v : closedPoints X.left, (PadicAlgCl.valued ℓ).v (f.u v).val = 1

/-- The valuation-one condition unfolds to its pointwise form. -/
theorem Eigenform.u_mem_integer_iff (f : Eigenform X (PadicAlgCl ℓ)) :
    Eigenform.u_mem_integer X f ↔
      ∀ v : closedPoints X.left, (PadicAlgCl.valued ℓ).v (f.u v).val = 1 := Iff.rfl

end

namespace Eigenform

variable {k : Type u} [Field k] [Finite k]
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {X : SchemeOverField k} [LocallyOfFiniteType X.hom] [ConnectedSpace X.left]
variable {xbar : GeometricPoint X.left}
variable {E : Type v} [Field E] [Algebra E (PadicAlgCl ℓ)] [TopologicalSpace E]

variable {f : Eigenform X (PadicAlgCl ℓ)}

end Eigenform

end AlgebraicGeometry.SchemeOverField
