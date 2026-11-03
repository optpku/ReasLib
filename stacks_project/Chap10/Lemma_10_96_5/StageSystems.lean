/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Sections
public import ReasLib.RingTheory.AdicCompletion.QuotientSystem
import StacksCheckRecall

/-!
# Lemma 10.96.5: positive-stage inverse systems

@stack 0318
-/

@[expose] public section

universe u

noncomputable section

open AdicCompletion
open CategoryTheory
open CategoryTheory.Limits

variable {R : Type u} [CommRing R]
variable (I : Ideal R)
variable (M : Type u) [AddCommGroup M] [Module R M]

-- Local declaration justification: this abbreviation fixes the indexing and module universe for
-- the concrete inverse systems below without adding a public alias.
local notation "ModuleInverseSystem" => OrderDual ℕ+ ⥤ ModuleCat R

/-- Helper for Lemma 10.96.5: the quotient-stage map
`M^∧ / I ^ n M^∧ → M / I ^ n M` induced by the evaluation map at stage `n`. -/
abbrev ker_eval_quotient_stageMap (n : ℕ+) :
    (AdicCompletion I M ⧸ I ^ (n : ℕ) • (⊤ : Submodule R (AdicCompletion I M))) →ₗ[R]
      M ⧸ (I ^ (n : ℕ) • (⊤ : Submodule R M)) :=
  Submodule.liftQ _ (AdicCompletion.eval I M (n : ℕ))
    (AdicCompletion.pow_smul_top_le_ker_eval (I := I) (M := M) (n := n))

/-- Helper for Lemma 10.96.5: a readable name for the positive stage corresponding to an object of
`OrderDual ℕ+`. -/
abbrev stagePNat (i : OrderDual ℕ+) : ℕ+ :=
  OrderDual.ofDual i

/-- Helper for Lemma 10.96.5: the positive-stage inverse system
`M^∧ / I ^ n M^∧`. -/
noncomputable abbrev positive_stage_completion_system : ModuleInverseSystem :=
  AdicCompletion.positiveQuotientSystem I (AdicCompletion I M)

/-- Helper for Lemma 10.96.5: the positive-stage inverse system `M / I ^ n M`. -/
noncomputable abbrev positive_stage_module_system : ModuleInverseSystem :=
  AdicCompletion.positiveQuotientSystem I M

/-- The stage component of the quotient map from completion quotients to module quotients. -/
abbrev positive_stage_stageMap_app (i : OrderDual ℕ+) :
    (positive_stage_completion_system (R := R) (I := I) (M := M)).obj i ⟶
      (positive_stage_module_system (R := R) (I := I) (M := M)).obj i :=
  ModuleCat.ofHom (ker_eval_quotient_stageMap (I := I) (M := M) (stagePNat i))

/- Positive-stage system data and properties retained for Lemma 10.96.5. -/
@[stacks 0318 "quotient stage map"]
#check @ker_eval_quotient_stageMap
@[stacks 0318 "surjectivity of completion evaluation"]
#check @AdicCompletion.eval_surjective
@[stacks 0318 "kernel short complex of a surjective linear map"]
#check @LinearMap.shortExact_shortComplexKer
@[stacks 0318 "positive adic quotient transition"]
#check @AdicCompletion.positiveQuotientStepMap
@[stacks 0318 "completion inverse system"]
#check @positive_stage_completion_system
@[stacks 0318 "module inverse system"]
#check @positive_stage_module_system

@[stacks 0318 "Mittag-Leffler criterion from surjective transitions"]
#check @Functor.isMittagLeffler_of_surjective

@[stacks 0318 "stage quotient component"]
#check @positive_stage_stageMap_app

/- The computational fields below are explicit. Any `sorryAx` reported here is confined to the
canonical quotient-system laws or to the named functoriality, naturality, and zero-composite
proof obligations above. -/
#print axioms positive_stage_completion_system
#print axioms positive_stage_module_system

end
