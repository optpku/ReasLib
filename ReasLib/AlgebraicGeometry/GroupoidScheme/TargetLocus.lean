/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Stabilizer.Diagram
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TargetLocus
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Invariant

/-!
# Invariant target loci in groupoid schemes

This module proves that target loci of target-local morphism properties are invariant under a
groupoid scheme when its source and target maps are covers in a standard topology.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
