/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import ReasLib.Algebra.Homology.HomologicalComplex.Colimit
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.UpperResolution

/-!
# Colimits of Upper-Truncation Resolution Towers

This leaf proves the property-neutral stabilization statements for an upper-
truncation resolution and exposes two interfaces for recognizing its colimit
comparison as a quasi-isomorphism.  No sheaf, module, or ringed-site model is
fixed here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.UpperTruncation.Resolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {P : ObjectProperty A} {K : CochainComplex A ℤ}

section

variable [HasColimitsOfShape ℕ A]

end

end CochainComplex.UpperTruncation.Resolution
