/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Locus
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Cancellation
public import ReasLib.RingTheory.Flatness.LocalCriterion.ClosedFiber.FinitePresentation

/-!
# Scheme fibers and the finitely presented flatness criterion

This module re-exports flatness loci, supports of scheme modules, fibers of
composite morphisms, and flatness for scheme morphisms. It also exposes
cancellation for finite presentation and the local algebra interface for the
closed-fiber criterion under essential finite presentation hypotheses.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
