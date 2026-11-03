/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StrictTransform.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.IsomorphismLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Support

/-!
# Proper morphisms and admissible blowups of algebraic spaces

A proper morphism of quasi-compact, quasi-separated algebraic spaces that is an
isomorphism near a closed subset of a quasi-compact open admits an admissible
blowup whose strict transform is an isomorphism near the closure of that subset.
A proper morphism to a quasi-compact, quasi-separated algebraic space that is an
isomorphism over a quasi-compact open admits an admissible blowup whose strict
transform is globally an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
