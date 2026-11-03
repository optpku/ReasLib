/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_96_5.StageSystems
import StacksCheckRecall

@[expose] public section

/-!
Positive-stage inverse-limit support for Lemma 10.96.5.
@stack 0318
-/

universe u

noncomputable section

open AdicCompletion
open CategoryTheory
open CategoryTheory.Limits

variable {R : Type u} [CommRing R]
variable (I : Ideal R)
variable (M : Type u) [AddCommGroup M] [Module R M]

/-- Helper for Lemma 10.96.5: extend a cone on the positive-stage system `M / I ^ n M` by the
trivial zeroth stage. -/
noncomputable def positive_stage_module_family
    (s : Cone (positive_stage_module_system (R := R) (I := I) (M := M))) (n : ℕ) :
    s.pt →ₗ[R] (M ⧸ I ^ n • (⊤ : Submodule R M)) :=
  if hn : 0 < n then
    (s.π.app (OrderDual.toDual ⟨n, hn⟩)).hom
  else
    0

/-- Helper for Lemma 10.96.5: extend a cone on the positive-stage system
`M^∧ / I ^ n M^∧` by the trivial zeroth stage. -/
noncomputable def positive_stage_completion_family
    (s : Cone (positive_stage_completion_system (R := R) (I := I) (M := M))) (n : ℕ) :
    s.pt →ₗ[R]
      (AdicCompletion I M ⧸ I ^ n • (⊤ : Submodule R (AdicCompletion I M))) :=
  if hn : 0 < n then
    (s.π.app (OrderDual.toDual ⟨n, hn⟩)).hom
  else
    0

@[stacks 0318 "positive-stage module family"]
#check @positive_stage_module_family

@[stacks 0318 "positive-stage completion family"]
#check @positive_stage_completion_family

end
