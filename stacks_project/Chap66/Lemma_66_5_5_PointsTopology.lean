/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Induced
public import stacks_project.Chap65.Definition_65_6_3_Hom
public import stacks_project.Chap65.Lemma_65_6_2_OfOver
public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap66.Lemma_66_4_2_Comparison

/-!
# Open-quotient étale atlases on points of an algebraic space

The topology on the points of an algebraic space is presented by a scheme with a
surjective étale morphism whose induced map of underlying spaces is an open quotient.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Points

-- Preserve the old named argument while reusing the canonical theorem.

namespace OpenQuotientAtlas

end OpenQuotientAtlas

end AlgebraicGeometry.AlgebraicSpace.Points

