/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Completion

/-!
# Derived completion over a Noetherian ring

@stack 0922
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

variable {A : Type u} [CommRing A]

local notation "DMod" => DerivedCategory (ModuleCat A)

/- Proposition 15.95.2: over a Noetherian ring, the derived limit of the ideal-power quotient
tensor tower is the reflector from `D(A)` to the full subcategory of objects derived complete
with respect to the ideal. -/
section

variable [IsNoetherianRing A]

end

/- The source comparison is carried by explicit maps to every quotient-tensor stage and a
derived-limit presentation of the target. -/

/- The Noetherian criterion identifies derived completeness with invertibility of the canonical
completion comparison. -/
section

variable [IsNoetherianRing A]

end
