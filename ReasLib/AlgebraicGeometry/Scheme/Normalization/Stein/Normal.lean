/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stein.Proper
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.Integral
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections

/-!
# Stein factorization and normality

This module collects prerequisites for Stein factorization and re-exports
normalization via generic-point residue fields and the theory of integral
birational morphisms. It also exposes the algebra of global sections of a
scheme over an affine base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
