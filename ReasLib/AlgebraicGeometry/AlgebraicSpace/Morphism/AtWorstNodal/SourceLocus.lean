/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Topology.Sets.Opens
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.AtWorstNodal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# At-worst-nodal source loci of morphisms of algebraic spaces

The source locus is constructed from the supremum of opens on which the
restriction is at-worst-nodal of relative dimension 1. For flat, locally finitely
presented morphisms, it is the largest such open and commutes with arbitrary
base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CategoryTheory.Limits
  TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AtWorstNodal

end AlgebraicGeometry.AlgebraicSpace.AtWorstNodal
