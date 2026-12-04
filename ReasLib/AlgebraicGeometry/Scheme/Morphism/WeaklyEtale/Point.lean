/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Weakly étale morphisms, residue fields, and separable closures

This module re-exports weakly étale morphisms, which are flat morphisms with
flat diagonal, together with the theory of residue fields of scheme points.
The latter describes maps from the spectrum of a field by a point and an
embedding of its residue field. The imports also provide separably closed
fields and separable closures.
-/

open AlgebraicGeometry CategoryTheory Scheme

universe u

@[expose] public section

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
