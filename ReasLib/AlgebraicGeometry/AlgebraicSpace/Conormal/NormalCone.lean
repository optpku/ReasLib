/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Symmetric

/-!
# Normal cones and normal bundles of immersions of algebraic spaces

The normal cone of an immersion of algebraic spaces is the relative spectrum of its
total conormal algebra. The normal bundle is the relative spectrum of the symmetric
algebra of its conormal sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

variable {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]

end AlgebraicGeometry.AlgebraicSpace
