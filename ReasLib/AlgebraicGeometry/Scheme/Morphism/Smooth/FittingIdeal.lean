/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Locus.Representability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.LocalCriterion

/-!
# Relative differentials and Fitting loci for smooth morphisms

This module re-exports quasi-coherence of relative differentials and their finite-type
property for locally finite-type morphisms. It also re-exports the representation of
local generation and fixed rank by Fitting loci of finite-type quasi-coherent modules,
pointwise bounds on fibre dimension, and local criteria for smoothness.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
