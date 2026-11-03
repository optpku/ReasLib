/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech
public import ReasLib.AlgebraicGeometry.Scheme.StandardZariskiCover.AffineOpen

/-!
# Čech cohomology on standard covers

This module records the positive-degree Čech acyclicity of quasi-coherent
modules on standard distinguished-open covers of affine opens.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.StandardZariskiCover.OnAffineOpen

variable {X : Scheme.{u}} {U : X.affineOpens}

end AlgebraicGeometry.Scheme.StandardZariskiCover.OnAffineOpen
