/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Intersections of morphism properties

Two-out-of-three and stability under retracts pass to arbitrary intersections.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category* C] {ι : Type*} {W : ι → MorphismProperty C}

instance HasTwoOutOfThreeProperty.iInf [∀ i, (W i).HasTwoOutOfThreeProperty] :
    (⨅ i, W i).HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg := by
    simp only [iInf_iff] at hg hfg ⊢
    exact fun i => (W i).of_postcomp f g (hg i) (hfg i)
  of_precomp f g hf hfg := by
    simp only [iInf_iff] at hf hfg ⊢
    exact fun i => (W i).of_precomp f g (hf i) (hfg i)

instance IsStableUnderRetracts.iInf [∀ i, (W i).IsStableUnderRetracts] :
    (⨅ i, W i).IsStableUnderRetracts where
  of_retract h hg := by
    simp only [iInf_iff] at hg ⊢
    exact fun i => of_retract h (hg i)

end CategoryTheory.MorphismProperty
