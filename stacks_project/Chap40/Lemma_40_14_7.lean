/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.AffineOpen.BasicOpen
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 40.14.7: for a finite, finitely presented groupoid scheme immersed in
`Spec A`, an ideal whose zero locus is disjoint from the object image and whose union
with that image is closed contains an element `h` such that
`j ⁻¹ᵁ PrimeSpectrum.basicOpen h` is invariant, affine, and contains the prescribed
finite family of points whose orbits consist of generic points. -/

