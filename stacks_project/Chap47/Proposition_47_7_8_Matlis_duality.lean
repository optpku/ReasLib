/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.MatlisDuality.Duality
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace LinearMap.IsInjectiveHull

variable (R E : Type u) [CommRing R] [IsNoetherianRing R] [IsCompleteLocalRing R]
  [AddCommGroup E] [Module R E] [Module.Injective R E]
  {ι : IsLocalRing.ResidueField R →ₗ[R] E} (hι : ι.IsInjectiveHull)

/- Proposition 47.7.8 (Matlis duality) -/

end LinearMap.IsInjectiveHull
