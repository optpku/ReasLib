/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Beilinson.Generator
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Linear
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.TwistCohomology.Naturality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The Beilinson endomorphism algebra of projective space

This module presents the endomorphisms of the standard finite sum of negative twists on
projective space as matrices whose entries have the prescribed homogeneous degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.Beilinson

variable (A : Type u) [CommRing A] (n : ℕ)

end AlgebraicGeometry.ProjectiveSpace.Beilinson

end
