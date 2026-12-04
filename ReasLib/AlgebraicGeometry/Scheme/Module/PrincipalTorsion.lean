/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Module.GlobalSections.Linear
public import ReasLib.CategoryTheory.InverseSystem.Sequential.PrincipalTorsion.Kernel
public import ReasLib.CategoryTheory.InverseSystem.Sequential.PrincipalTorsion.Quotient

/-!
# Principal torsion systems for scheme modules

This module re-exports quasi-coherent module sheaves and scalar multiplication by
global functions on sections over opens. It also exports two presentations of
sequential inverse systems associated to a scalar: kernels of its positive powers
on an object where it acts epimorphically, and cokernels of its positive powers.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules.PrincipalTorsion

end AlgebraicGeometry.Scheme.Modules.PrincipalTorsion
