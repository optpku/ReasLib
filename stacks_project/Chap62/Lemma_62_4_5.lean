/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.Specialization.Pushforward
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

/- Lemma 62.4.5: if `R` is a discrete valuation ring with fraction field `K` and
residue field `κ`, and `f : X ⟶ Y` is a proper morphism of schemes locally of
finite type over `R`, then specialization of `r`-cycles commutes with proper
pushforward: `Y.hom.cycleSpecialization r ∘ mapHom (genericFiberMap f)` equals
`mapHom (specialFiberMap f) ∘ X.hom.cycleSpecialization r` on `Z_r`. -/

/- Specialization of an `r`-cycle on the generic fibre, then proper pushforward
on the special fibre, agrees with proper pushforward on the generic fibre
followed by specialization. -/

end AlgebraicGeometry.CycleGroup
