/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Spec.Topology

/-!
# Affine Criteria for Geometric Irreducibility

This leaf owns the ring-level presentations of geometric irreducibility for an
affine algebra over a field.  The source item's four-way `TFAE` is represented
by atomic equivalences: finite separable extensions, an arbitrary chosen
separable closure, and an arbitrary chosen algebraic closure.  The canonical
closure names below are convenience specializations of those class-parametric
owners.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat
open scoped TensorProduct

universe u v

namespace AlgebraicGeometry.SchemeOverField

namespace GeometricallyIrreducible.Spectrum

section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

end

end GeometricallyIrreducible.Spectrum

end AlgebraicGeometry.SchemeOverField
