/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.ChowCohomology.FirstChern.Commutation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Imports for first Chern class vanishing

This module re-exports the first Chern class commutation interface alongside
Krull dimension, finite type morphisms, and ample invertible modules. These
are the ingredients for studying when products of first Chern classes of
ample invertible modules vanish in operational Chow cohomology.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology

end AlgebraicGeometry.ChowCohomology
