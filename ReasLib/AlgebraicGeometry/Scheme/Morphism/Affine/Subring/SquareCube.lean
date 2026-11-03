/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Subring.SquareCube
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Subring
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Subalgebra
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.FilteredColimit

/-!
# Affine universal homeomorphisms from square-cube adjunctions

This module characterizes affine universal homeomorphisms inducing residue-field isomorphisms in
terms of finite successive square-cube adjunctions of the corresponding subring.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.UniversalHomeomorphism.SquareCube

variable {B : Type u} [CommRing B]

end AlgebraicGeometry.UniversalHomeomorphism.SquareCube
