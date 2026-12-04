/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Locality of dualizing complexes

This module groups the intrinsic derived-category formulation of dualizing
complexes with derived pullback and Koszul complexes on principal opens. These
interfaces allow dualizing complexes on locally Noetherian schemes to be studied
through restriction to affine opens and their principal open subsets.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
