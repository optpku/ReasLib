/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.Construction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant

/-!
# Background for determinant functors on schemes

This module brings together the determinant imports for perfect complexes on
schemes and the ingredients for constructing determinant lines from affine
restrictions. The construction imports include sections over the whole
ringed space, the setting for global sections of the resulting lines.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace ActualGlobalDeterminant

open ActualAffineRestriction

variable (X : Scheme.{u})

end ActualGlobalDeterminant
