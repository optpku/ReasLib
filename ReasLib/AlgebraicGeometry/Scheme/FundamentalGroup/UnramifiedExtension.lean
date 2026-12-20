/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import ReasLib.RingTheory.RingHom.Local.AtPrime
public import ReasLib.RingTheory.Unramified.Basic

/-!
# Unramified extensions of a scheme's function field

For an integral scheme and a finite extension of its function field,
`UnramifiedIn` says that the normalization morphism in that extension is unramified.
For a normal integral scheme, `maximalUnramifiedExtension` is the supremum, inside
a separable closure, of the finite intermediate fields satisfying this condition.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.FunctionFieldExtension

/-- `X` is unramified in a finite extension `L` of its function field if the
normalization morphism of `X` in `L` is unramified. -/
def UnramifiedIn
    (X : Scheme.{u}) [IsIntegral X]
    (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L] : Prop :=
  Unramified (map X L).fromNormalization

/-- The union `M` of the finite subextensions of `SeparableClosure K` in which
the normal integral scheme `X` with function field `K` is unramified. -/
noncomputable def maximalUnramifiedExtension
    (X : Scheme.{u}) [IsIntegral X] (hX : X.isNormal) :
    IntermediateField X.functionField (SeparableClosure X.functionField) :=
  ⨆ (L : IntermediateField X.functionField (SeparableClosure X.functionField))
    (_ : FiniteDimensional X.functionField L)
    (_ : UnramifiedIn X L), L

end AlgebraicGeometry.Scheme.FunctionFieldExtension
