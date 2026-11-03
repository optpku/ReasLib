/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization

/-!
# Normalization after a field extension

This leaf owns the normalized base change of an algebraic scheme over a field.
It records the finiteness hypotheses needed by the generic-point normalization
construction before packaging the resulting scheme over the extension field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.FieldExtension.Normalization

variable {k : Type u} [Field k]

end AlgebraicGeometry.FieldExtension.Normalization
