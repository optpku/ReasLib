/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Regularity
public import ReasLib.RingTheory.Etale.FieldCriterion

/-!
# Relative differentials and global sections over fields

This module re-exports the sheaf of relative differentials and its universal derivation for
morphisms of ringed spaces, together with results on global sections of proper schemes over
fields. It also exports geometric regularity results for smooth schemes over fields and the
Kähler-differential criterion for étale algebras over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

end AlgebraicGeometry.Scheme.RelativeDifferentials
