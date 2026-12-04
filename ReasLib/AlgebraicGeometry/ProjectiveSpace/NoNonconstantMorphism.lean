/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Nonconstant
public import Mathlib.Basic.Complex.Basic

/-!
# Projective space over an affine base and nonconstant morphisms

This module re-exports standard projective space as an object over the spectrum of
a commutative ring, together with the predicate that a scheme morphism sends two
source points to distinct target points. It also re-exports the basic theory of
the complex numbers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

namespace AlgebraicGeometry.ProjectiveSpace

end AlgebraicGeometry.ProjectiveSpace
