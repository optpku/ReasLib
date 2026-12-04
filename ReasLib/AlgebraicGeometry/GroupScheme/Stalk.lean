/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import ReasLib.AlgebraicGeometry.GroupScheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Stalk.Local
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local

/-!
# Imports for local rings of group schemes

This module re-exports results on minimal prime ideals and the choice of an
irreducible component through the identity of a group scheme over a field.
It also exports the algebra structures on stalks and residue fields of schemes
over a field, together with local comparisons after extending the base field.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

noncomputable section

end

end AlgebraicGeometry.GroupScheme
