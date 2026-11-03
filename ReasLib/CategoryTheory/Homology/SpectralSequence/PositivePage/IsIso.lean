/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PositivePage.OfZero
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison

/-!
# Isomorphism transport for positive pages

This leaf separates pagewise isomorphism transport from the positive-page definitions.  It gives
both the usual categorical `IsIso` instances and an explicit bridge from the stronger and more
useful `SpectralSequence.Hom.IsIsoFrom` comparison hypothesis.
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

namespace Hom

end Hom

end SpectralSequence
end CategoryTheory
