/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.AdicCompletion
import StacksCheckRecall

/-!
# Derived completion of finite-flat tensors and localizations

@stack 0EEU
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

-- Local instance justification (search instability): expose the standard
-- derived localization only while spelling the comparison morphisms.
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

local notation "DMod" => DerivedCategory (ModuleCat A)

section

variable (M : Type u) [AddCommGroup M] [Module A M]

/- The comparison map is the universal derived-completion lift of the ordinary completion map. -/

end

/- Lemma 15.95.6 (1): for a finite module `M` and flat module `N`, derived completion of
`(M ⊗[A] N)[0]` is the degree-zero object on its ordinary adic completion. -/
section

variable (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
variable (N : Type u) [AddCommGroup N] [Module A N] [Module.Flat A N]

end

/- Lemma 15.95.6 (2): derived completion of the localization of a finite module is the
degree-zero object on its ordinary adic completion. -/
section

variable (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]

end
