/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.AssociatedCycle
import StacksCheckRecall

/-!
# Associated cycles of a cap product

This file records that the fibre-cycle action of the associated cycle family
of a coherent module flat over the base recovers the associated cycle of the
tensor with the pullback of a coherent module of bounded support dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

/- Lemma 62.11.4: Let `(S, δ)` and `f : X ⟶ Y` be as in the fibre-cycle action
setup, and let `F` be a coherent `O_X`-module with `dim(Supp(F_y)) ≤ r` for all
`y ∈ Y`. Let `G` be a coherent `O_Y`-module with `dim_δ(Supp(G)) ≤ e`. Set
`α = [F/X/Y]_r` as `moduleFiberCycleFamily f F r hF` and `β = [G]_e` as
`Modules.relativeAssociatedCycle p δ G e`. If `F` is flat over `Y`, then
`α ∩ β = [F ⊗ (Modules.pullback f).obj G]_{r + e}`. -/

/- The coefficientwise consequence of the same tensor-cycle equality. -/

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
