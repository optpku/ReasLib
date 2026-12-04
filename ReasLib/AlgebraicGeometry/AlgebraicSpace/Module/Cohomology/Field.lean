/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Modules
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Cohomology of modules on algebraic spaces over a field

This module collects the sheaf cohomology and module theory used for algebraic spaces
over the spectrum of a field. It re-exports modules on the small étale site, the algebra
structure on global functions of a scheme over an affine base, and the Mathlib foundations
for sheaf cohomology.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules

variable {k : Type u} [Field k] {X : AlgebraicSpace (Spec (CommRingCat.of k))}

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules
