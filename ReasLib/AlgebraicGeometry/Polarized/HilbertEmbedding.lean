/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Relative.TwistCohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.HilbertPolynomial
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Yoneda.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Fiber
public import ReasLib.RingTheory.Polynomial.Numerical
public import ReasLib.Topology.Noetherian.Basic
public import ReasLib.AlgebraicGeometry.Polarized.AlgebraicStack
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology

/-!
# Hilbert-embedded polarized schemes

Field-valued representatives with fixed Hilbert polynomial and projective
embedding dimension define a locus whose subsets are Noetherian and quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open FiberedCategoryOver.Groupoids BasedCategory.Yoneda.Identity
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Polarized

end AlgebraicGeometry.Polarized
