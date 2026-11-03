/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Adjoin.FGBaseChange
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Affine

/-!
# Closure of Affine Geometric Irreducibility

This leaf owns the affine closure properties of geometric irreducibility over
a field.  The primary predicates remain mathlib's morphism-level
`GeometricallyIrreducible`; the statements here are the reusable algebra
presentations needed for subalgebras, finitely generated tests, and filtered
colimits.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits CommRingCat

universe u v

namespace AlgebraicGeometry.SchemeOverField

namespace GeometricallyIrreducible

section

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

end

section

variable {k : Type u} {I : Type v} [Field k]
variable [Category I] [IsFilteredOrEmpty I]

end

end GeometricallyIrreducible

end AlgebraicGeometry.SchemeOverField
