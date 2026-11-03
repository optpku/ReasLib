/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.Specialization.FlatPullback
import StacksCheckRecall

/-!
# Lemma 62.4.4

Specialization of cycles over a discrete valuation ring commutes with flat
pullback along a morphism of relative dimension `e`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

/- Lemma 62.4.4: if `R` is a discrete valuation ring with fraction field `K`
and residue field `κ`, `X` is locally of finite type over `R`, and
`f : X' ⟶ X` is locally of finite type, flat, and of relative dimension `e`,
then specialization of cycles over `R` commutes with flat pullback:
`(X'.hom.cycleSpecialization (r + e)).comp (genericFiberFlatPullback f e r)`
equals `(specialFiberFlatPullback f e r).comp (X.hom.cycleSpecialization r)`
as maps `Z_r(X_K) → Z_{r+e}(X'_κ)`. -/

/- Specialization of an `r`-cycle on the generic fibre, then flat pullback on
the special fibre, agrees with flat pullback on the generic fibre followed by
specialization. -/

end AlgebraicGeometry.CycleGroup
