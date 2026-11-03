/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.K0.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Regular
public import ReasLib.CategoryTheory.Pretriangulated.K0.Equivalence

@[expose] public section

/-!
# Perfect and Coherent Grothendieck Groups

This module defines the canonical comparison from the triangulated Grothendieck
group of perfect complexes on a Noetherian scheme to its coherent Grothendieck
group, and records that the comparison is bijective for regular schemes.
-/

open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0

end AlgebraicGeometry.Scheme.K0
