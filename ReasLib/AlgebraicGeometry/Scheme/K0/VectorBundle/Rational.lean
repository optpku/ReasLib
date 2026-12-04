/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Pullback
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Rational coefficients in vector bundle K-theory

This module re-exports the pullback infrastructure for the Grothendieck ring
of vector bundles and the tensor product of algebras. Tensoring that
Grothendieck ring over the integers with the rationals gives vector bundle
K-theory with rational coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.VectorBundleK0

end AlgebraicGeometry.Scheme.VectorBundleK0
