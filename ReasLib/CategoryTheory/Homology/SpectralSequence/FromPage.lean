/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PositivePage
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restricting spectral sequences to later pages

This file changes only the lower page bound of an existing spectral sequence.  It is useful when
comparing constructions that naturally begin on different pages, without adjoining artificial
earlier pages.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {κ : Type*} {c : ℤ → ComplexShape κ}

/-- Restrict a spectral sequence to the pages beginning at a later page. -/
@[stacks 011O "restriction to a later spectral-sequence page"]
abbrev fromPage {r₀ : ℤ} (E : SpectralSequence C c r₀) (r₁ : ℤ) (h : r₀ ≤ r₁) :
    SpectralSequence C c r₁ where
  page r hr := E.page r (h.trans hr)
  iso r r' pq hrr' hr := E.iso r r' pq hrr' (h.trans hr)

namespace FromPage

variable {r₀ r₁ : ℤ}

/-- Restrict a morphism of spectral sequences to the pages beginning at `r₁`. -/
@[stacks 011O "map after restricting to a later spectral-sequence page"]
abbrev map (h : r₀ ≤ r₁) {E E' : SpectralSequence C c r₀} (f : E ⟶ E') :
    fromPage E r₁ h ⟶ fromPage E' r₁ h where
  hom r hr := f.hom r (h.trans hr)
  comm r r' pq hrr' hr := f.comm r r' pq hrr' (h.trans hr)

namespace Functor

end Functor

end FromPage

namespace Page.Two

/-- Regard a spectral sequence beginning at page zero as one beginning at page two. -/
@[stacks 011O "page-two restriction"]
abbrev ofZero (E : SpectralSequence C c 0) : SpectralSequence C c 2 :=
  fromPage E 2 zero_le_two

end Page.Two

end CategoryTheory.SpectralSequence
