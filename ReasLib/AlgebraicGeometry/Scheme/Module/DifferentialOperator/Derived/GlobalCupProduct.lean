/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.RelativeCupProduct

/-!
# Derived tensor and global sections for cup products

This module re-exports the two-variable derived tensor product for modules on
ringed spaces, the global-sections ring of a scheme and its algebra structure
over an affine base, and the relative cup product interfaces. Together these
imports provide the coefficient categories and tensor constructions used to
formulate cup products on global sections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kunneth

section Canonical

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

end Canonical

end AlgebraicGeometry.Scheme.Modules.Kunneth

end
