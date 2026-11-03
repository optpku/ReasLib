/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local
public import ReasLib.RingTheory.MvPolynomial.Jacobian
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Jacobian criteria for quotient-spectrum morphisms

This file relates full rank of a residue-field Jacobian to pointwise
unramifiedness and, in the square case, flatness and étaleness.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.JacobianCriterion

end AlgebraicGeometry.JacobianCriterion
