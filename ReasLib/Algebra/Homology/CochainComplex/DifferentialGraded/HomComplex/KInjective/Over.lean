/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.DerivedHom.Over

/-!
# K-injective computation of explicit-base-ring derived Hom

This leaf turns the generic `R`-linear derived-Hom comparison into a resolution-level
equivalence.  The K-injective resolution object itself is owned by the cochain-complex
resolution modules; this file only owns the Hom computation.
-/

@[expose] public section

noncomputable section

universe r u v w

open CategoryTheory
open CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over.RHom

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

end CategoryTheory.CochainComplex.Enriched.Over.RHom
