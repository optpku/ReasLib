/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Adjoin.FGBaseChange
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Group.Idempotent.Map
public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected.FiniteSeparable
public import ReasLib.Topology.ConnectedComponents.Maps

/-!
# Closure of Affine Geometric Connectedness

This leaf owns closure of mathlib's canonical `GeometricallyConnected`
predicate for affine algebras over a field.  It is deliberately parallel to
the irreducible leaf while keeping the two distinct obstruction arguments out
of the public API.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits CommRingCat
open scoped TensorProduct

universe u v

namespace AlgebraicGeometry.SchemeOverField

namespace GeometricallyConnected

section

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

end

section

variable {k : Type u} {I : Type v} [Field k]
variable [Category I] [IsFilteredOrEmpty I]

end

end GeometricallyConnected

namespace GeometricallyConnected.Spectrum

section

variable {k S : Type u}
variable [Field k] [CommRing S] [Algebra k S]

end

end GeometricallyConnected.Spectrum

namespace GeometricallyConnected.TensorProduct

section

variable {k R S : Type u}
variable [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

end

end GeometricallyConnected.TensorProduct

end AlgebraicGeometry.SchemeOverField
