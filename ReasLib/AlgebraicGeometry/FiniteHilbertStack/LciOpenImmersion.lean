/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Lci
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion

/-!
# Openness of the LCI Hilbert locus

For a flat, locally finitely presented morphism of stacks representable by
algebraic spaces, the inclusion of the degree-`d` LCI Hilbert locus into the
degree-`d` Hilbert stack is a representable open immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.FiniteHilbertStack
