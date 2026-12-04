/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.Target
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

/-!
# Blowups, fibre dimensions, and local cohomology

This module re-exports the universal property of blowups and the ideal-sheaf
description on affine schemes. It also brings together the Krull dimension of
scheme-theoretic fibres and the local-cohomological dimension of a finitely
generated ideal, defined via upper bounds on the local cohomology of the ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
