/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Stratification
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Topology.Constructible

/-!
# Imports for decompositions of quasi-finite morphisms

This module re-exports quasi-finiteness and finite presentation for scheme morphisms,
together with finite locally free and étale morphisms. It also makes available
thickenings, scheme reduction, and stratification, alongside the topology of
constructible sets.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
