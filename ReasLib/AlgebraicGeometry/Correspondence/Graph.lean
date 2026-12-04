/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import ReasLib.AlgebraicGeometry.BivariantClass.Rationalization
public import ReasLib.AlgebraicGeometry.ChowCohomology
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Graph
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Product
public import ReasLib.RingTheory.Catenary.Field
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine

/-!
# Imports for graph correspondences

This module re-exports the graph map of a morphism of schemes over a field
into the product over that field. It collects the proper pushforward,
rational coefficients, and operational Chow cohomology imports used to
pass from graph maps to Chow correspondences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

end AlgebraicGeometry.Correspondence
