/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.PageOne
import StacksCheckRecall

/-!
# The First Differential of a Filtered-Complex Spectral Sequence

The reusable two-step quotient, boundary-map page, and filtration-raising API are owned by
`ReasLib.CategoryTheory.Filtration.Complex.PageOne`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
variable  (hK hK' : K.RaisesFiltration)
variable (p q n n' : ℤ)

#check FilteredObject.Hom.RaisesFiltrationBy

#check FilteredComplex.Differential.RaisesFiltrationBy

/- Lemma 12.24.3 (1) (012N): for an associated spectral sequence, `d₁` is the boundary map
of the canonical two-step quotient sequence. -/

/- Lemma 12.24.3 (2) (012N): a differential which raises the filtration induces zero
differentials on all graded-piece complexes. -/

/- Lemma 12.24.3 (3) (012N): in the filtration-raising case, first-page cohomology is the
underlying graded-piece object. -/

/- Lemma 12.24.3 (4) (012N): after this identification, `d₁` is the map on graded pieces
induced by the original differential. -/

