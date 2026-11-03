/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Renumber
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison

/-!
# Functoriality of spectral-sequence renumbering

The canonical page-and-bidegree renumbering is a construction on spectral sequences, not merely
on their underlying pages.  This file owns its morphism, functor, and comparison API.  Keeping the
map layer separate from the object definition makes the latter useful in lightweight imports while
giving downstream constructions a canonical naturality entry point.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory
namespace CohomologicalSpectralSequence
namespace Renumber

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Functor

end Functor

end Renumber
end CohomologicalSpectralSequence
end CategoryTheory
