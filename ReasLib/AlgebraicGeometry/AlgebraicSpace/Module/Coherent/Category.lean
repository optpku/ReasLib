/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Coherent module sheaves on the small étale presentation site

This is the full subcategory of coherent objects in `AlgebraicSpace.Modules`, with its
canonical inclusion. Coherence is the ringed-site predicate; the slice sheafification
instances are the prerequisites for that predicate. The source specialization to locally
Noetherian spaces is Definition 69.12.1, Stacks Tag 07UA.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Coh

end Coh

end AlgebraicGeometry.AlgebraicSpace
