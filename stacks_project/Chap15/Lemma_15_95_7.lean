/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.TensorPseudoCoherent
import StacksCheckRecall

/-!
# Derived completion and pseudo-coherent tensor factors

@stack 0EEV
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DerivedTensorProduct

universe u

-- Local instance justification (search instability): expose the standard
-- derived localization only while spelling the tensor-completion comparisons.
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

local notation "DMod" => DerivedCategory (ModuleCat A)
local notation "DModMinus" => DerivedCategory.Minus (ModuleCat A)

/- Lemma 15.95.7 (1): completion of a bounded-above complex commutes with derived tensoring by a
finite module placed in degree zero. -/
section

variable (K : DModMinus) (M : ModuleCat A) (hM : Module.Finite A M)

end

/- Lemma 15.95.7 (2): completion of a bounded-above complex commutes with derived tensoring by a
pseudo-coherent complex. -/
section

variable (K : DModMinus) (L : DMod) (hL : L.IsPseudoCoherent)

end
