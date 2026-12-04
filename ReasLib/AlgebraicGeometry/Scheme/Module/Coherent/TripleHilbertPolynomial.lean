/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.TripleEulerCharacteristic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Restriction.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.CategoryTheory.Monoidal.InvertiblePower.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Topology.KrullDimension

/-!
# Imports for Hilbert polynomials of coherent triples

This module re-exports the Euler characteristic of a coherent triple and
the operations used to twist its modules by integral powers of an
invertible sheaf. Its imports cover tensor products of coherent modules,
monoidal restriction, and comparison of invertible powers under monoidal
functors. It also brings in support, Krull dimension, and the degree and
evaluation of polynomials.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.CoherentTriple

end AlgebraicGeometry.Scheme.Modules.CoherentTriple
