/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Category/ModuleCat/ChangeOfRings.lean
  StacksCore/Algebra/Category/ModuleCat/Limits.lean
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for limits and change of rings for modules -/

add_to_stacks 00D6 ModuleCat.directLimitIsColimit

add_to_stacks 05DQ "Base change `M ↦ S ⊗_R M` is left adjoint to restriction of scalars `N ↦
  N_R`. The tag writes the tensor product in the other order." ModuleCat.extendRestrictScalarsAdj

add_to_stacks 08YP "Restriction of scalars `N ↦ N_R` is left adjoint to coextension of scalars
  `M ↦ Hom_R(S, M)`." ModuleCat.restrictCoextendScalarsAdj
add_to_stacks 08YP "`Hom_R(N_R, M) → Hom_S(N, Hom_R(S, M))`, one direction of the tag's Hom-set
  formula." ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction
add_to_stacks 08YP "`Hom_S(N, Hom_R(S, M)) → Hom_R(N_R, M)`, the other direction of the tag's
  Hom-set formula." ModuleCat.RestrictionCoextensionAdj.HomEquiv.toRestriction
