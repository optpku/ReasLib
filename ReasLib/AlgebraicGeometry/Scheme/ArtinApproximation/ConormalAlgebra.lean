/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.RingTheory.AdicCompletion.Congruence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.GradedAlgebra
public import ReasLib.RingTheory.Algebra.TensorProduct.PolynomialResolution
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Cokernel.ArtinRees
public import ReasLib.RingTheory.MvPolynomial.RelationParameter.TensorProduct

/-!
# Conormal algebra imports for Artin approximation

This module re-exports imports for the associated graded algebra of the kernel
of a structure sheaf map and for pullback of graded algebra sheaves. It also
collects tools for polynomial presentations under tensor product and for
comparing associated graded cokernels via Artin–Rees.
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.ArtinApproximation

open Scheme.Modules

end AlgebraicGeometry.ArtinApproximation
