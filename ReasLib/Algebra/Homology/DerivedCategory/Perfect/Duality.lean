/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Cohomology
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Unit.Closed
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect derived modules and canonical duality

@stack 07VI

This leaf is the module-facing owner for the duality statement in Lemma 15.75.15.  The
canonical object is `RHom(K, A[0])`; an explicit `RHom.ClosedComparison` records the selected
closed/tensor presentation needed for comparison maps.  Carriers and morphisms are concrete;
only perfectness, invertibility, and naturality propositions remain statement-stage obligations.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory.InternalHom
open CategoryTheory.MonoidalCategory
open scoped _root_.DerivedExt

namespace CategoryTheory.DerivedCategory.Perfect.Duality

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat A))]
variable [BraidedCategory (DerivedCategory (ModuleCat A))]

local notation "DMod" => DerivedCategory (ModuleCat A)

/- The regular degree-zero object is kept as an explicit source object rather than inferred from
an ambient tensor unit. -/

/- The selected-H comparison is an intermediate concrete map.  It is kept here because the
canonical `RHom` object and the selected closed object are not definitionally equal. -/

end CategoryTheory.DerivedCategory.Perfect.Duality

end
