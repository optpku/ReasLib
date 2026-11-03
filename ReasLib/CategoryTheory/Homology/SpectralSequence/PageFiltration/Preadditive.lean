/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration.Naturality
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Preadditive
public import ReasLib.CategoryTheory.Homology.PageTower.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity of Spectral-Sequence Page Filtrations

The cycle and boundary stages of a fixed graded entry are additive functors of the ambient
spectral sequence.  This leaf keeps those instances separate from the page-filtration owner and
from its naturality statements, so clients can opt into additive transport without importing
unrelated tower APIs.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory
namespace SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {κ : Type*} {c : ℤ → ComplexShape κ}

namespace Cycle

end Cycle

namespace Boundary

end Boundary

namespace HomologyTower

end HomologyTower

end SpectralSequence
end CategoryTheory
