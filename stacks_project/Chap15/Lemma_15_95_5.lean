/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.FiniteModule
import StacksCheckRecall

/-!
# Lemma 15.95.5

@stack 09BA

The ordinary-completeness and finite-generation conclusions are owned by the reusable
derived-completion leaf.
-/

@[expose] public section

noncomputable section

universe u

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {I : Ideal A} {M : ModuleCat A}

-- Local instance justification (instance diamond): expose the canonical
-- completed-ring action only while checking the two completed-module conclusions.
attribute [local instance] IsAdicComplete.completedModule

section

variable [Module.Finite (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M))]

/- Lemma 15.95.5 (1): finite reduction of a derived-complete module implies ordinary adic
completeness. -/

/- Lemma 15.95.5 (2): the module is finite over the completed coefficient ring. -/

/- The ordinary completion of the module is finite over the completed ring under the same
hypotheses. -/

end

/- The core finite-generation theorem for an already adically complete module. -/
section

variable [IsAdicComplete I M]
variable [Module.Finite (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M))]

end
