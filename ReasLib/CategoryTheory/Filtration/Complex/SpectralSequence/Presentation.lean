/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.PageRepresentatives

/-!
# Presentations of Filtered-Complex Spectral Sequences

This file packages entrywise identifications of a spectral sequence with the explicit page
quotients of a filtered complex and provides transport of differentials and morphisms through
such presentations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex

/-- Transport the differential on the `r`-th spectral-sequence page to the explicit
`Zᵣ/Bᵣ` representatives in total degrees `n` and `n+1`. -/
@[stacks 012M "transported finite-page differential"]
noncomputable def Page.Differential.transport (K : FilteredComplex C)
    (E : CohomologicalSpectralSequence C 0)
    (e : ∀ (r : ℕ) (n p : ℤ),
      (E.page r).X (p, n - p) ≅ Page.Representative.quotient K r n p)
    (r : ℕ) (n p : ℤ) :
    Page.Representative.quotient K r n p ⟶
      Page.Representative.quotient K r (n + 1) (p + r) :=
  (e r n p).inv ≫
    (E.page r).d (p, n - p) (p + r, n + 1 - (p + r)) ≫
    (e r (n + 1) (p + r)).hom

/-- Transport a page component of a spectral-sequence morphism through chosen explicit
`Zᵣ/Bᵣ` presentations of its source and target. -/
@[stacks 012M "transported finite-page representative map"]
noncomputable def Page.Representative.transport {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (eK : ∀ (r : ℕ) (n p : ℤ),
      (E.page r).X (p, n - p) ≅ Page.Representative.quotient K r n p)
    (eL : ∀ (r : ℕ) (n p : ℤ),
      (E'.page r).X (p, n - p) ≅ Page.Representative.quotient L r n p)
    (φ : E ⟶ E') (r : ℕ) (n p : ℤ) :
    Page.Representative.quotient K r n p ⟶ Page.Representative.quotient L r n p :=
  (eK r n p).inv ≫ (φ.hom r).f (p, n - p) ≫ (eL r n p).hom

end FilteredComplex

end CategoryTheory
