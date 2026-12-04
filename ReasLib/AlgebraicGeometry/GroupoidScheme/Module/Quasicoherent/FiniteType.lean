/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent
public import ReasLib.RingTheory.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.ObjectProperty.Ind

/-!
# Finite-type groundwork for quasi-coherent modules on groupoid schemes

This module re-exports equivariant quasi-coherent modules on groupoid schemes
alongside generators of sheaves of modules and the theory of affine schemes.
It also provides free ring homomorphisms, whose targets are free as modules over
their sources, and the construction of filtered colimits of objects satisfying
a given property.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules

universe u

namespace AlgebraicGeometry.GroupoidScheme.QCoh

open Scheme.Hom

end AlgebraicGeometry.GroupoidScheme.QCoh
