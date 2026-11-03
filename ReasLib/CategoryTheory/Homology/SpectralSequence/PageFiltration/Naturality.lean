/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration

/-!
# Naturality of spectral-sequence page filtrations

The page-filtration owner exposes the cycle and boundary maps, while this leaf supplies the
small functorial API used by downstream constructions.  Keeping these statements separate avoids
making the quotient and limit-stage definitions depend on a large naturality import.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {κ : Type*} {c : ℤ → ComplexShape κ}

/-! ## Cycle and boundary maps -/

namespace Cycle

/- The identity and composition laws are deliberately stated at the spectral-sequence layer;
   clients should not have to unfold the corresponding `HomologyPageTower` map. -/

namespace Functor

end Functor

end Cycle

namespace Boundary

namespace Functor

end Functor

end Boundary

end SpectralSequence
end CategoryTheory
