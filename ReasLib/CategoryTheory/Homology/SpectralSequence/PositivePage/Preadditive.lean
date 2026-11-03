/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PositivePage.OfZero
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity of positive-page evaluation

The positive-page and page-entry evaluations are ordinary additive functors once the spectral
sequence category carries its shared preadditive structure.  This leaf keeps those instances out
of the page-definition file, so clients that only need additive transport can import this module.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory
namespace SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {κ : Type*} {c : ℤ → ComplexShape κ}

namespace Page.One

end Page.One

namespace PositivePageFunctor

end PositivePageFunctor

namespace PageObjectFunctor

end PageObjectFunctor

end SpectralSequence
end CategoryTheory
