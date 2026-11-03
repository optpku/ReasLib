/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Over

/-!
# Integral compatibility facade for K-injective localization

The canonical owner is `CochainComplex.Enriched.Over.KInjective`, whose explicit base-ring
parameter makes the model reusable for every linear enrichment.  The declarations below retain
the historical integral namespace while delegating all data and instances to that owner.
-/

@[expose] public section

noncomputable section

universe u v w g

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.KInjective

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.CochainComplex.Enriched.KInjective
