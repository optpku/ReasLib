/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PositivePage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial page-one views of zero-based spectral sequences

Forgetting the zeroth page acts on spectral-sequence morphisms as well as objects.  This file owns
that generic map and functor, together with the component, identity, and composition computations
needed by renumbering constructions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SpectralSequence.Page.One

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {κ : Type*} {c : ℤ → ComplexShape κ}

/-- Forgetting the zeroth page of a spectral-sequence morphism. -/
@[stacks 0BDU "page-one view of a zero-based spectral-sequence map"]
abbrev map {E E' : SpectralSequence C c 0} (f : E ⟶ E') :
    ofZero E ⟶ ofZero E' where
  hom r hr := f.hom r (zero_le_one.trans hr)
  comm r r' pq hrr' hr := f.comm r r' pq hrr' (zero_le_one.trans hr)

namespace Functor

end Functor

end CategoryTheory.SpectralSequence.Page.One
