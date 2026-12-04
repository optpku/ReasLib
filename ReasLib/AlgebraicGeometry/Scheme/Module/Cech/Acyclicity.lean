/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Acyclicity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine

/-!
# Čech acyclicity for scheme modules

This module brings together the Čech comparison for ringed-space modules and
the cohomology of modules on schemes. The comparison uses acyclicity on
nonempty finite intersections of the chosen opens to compute cohomology via
Čech cochains. The imports also expose the cohomology infrastructure for
quasi-coherent sheaves used in affine settings.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open AlgebraicGeometry.RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme
