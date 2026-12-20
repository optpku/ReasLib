/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Sites/Plus.lean
  StacksCore/CategoryTheory/Sites/Sheafification/PlusFunctorial.lean
  StacksCore/CategoryTheory/Sites/Sheafification/PlusPreservesSheaf.lean
  StacksCore/CategoryTheory/Sites/Sheafification/PlusSeparated.lean
  StacksCore/CategoryTheory/Sites/Sheafification/PlusUniversal.lean
  StacksCore/CategoryTheory/Sites/Sheafification/SheafificationAdjoint.lean
-/

module

public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Plus
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for the plus construction and sheafification -/

add_to_stacks 00W2 "the inclusion of sheaves into presheaves creates limits of any shape, so
  limits of diagrams of sheaves of sets exist and agree with the limits computed in presheaves"
  CategoryTheory.Sheaf.createsLimitsOfShape

add_to_stacks 00W4 "The presheaf `F⁺`. Mathlib builds the colimit over covering sieves rather
  than over covering families, i.e. the functor `L` of Stacks section 7.49; the functoriality in
  the object that 00W4 asserts is the `map` field of this functor, and its compatibility with
  composition `F⁺(U) → F⁺(V) → F⁺(W)` is `Functor.map_comp`, which is exactly what the proof of
  00W4 verifies." CategoryTheory.GrothendieckTopology.plusObj
add_to_stacks 00W4 "The canonical map of presheaves `F → F⁺` of 00W4."
  CategoryTheory.GrothendieckTopology.toPlus

add_to_stacks 00W5 "the plus construction is functorial: the canonical maps `F ⟶ F⁺` are natural
  in `F`" CategoryTheory.GrothendieckTopology.toPlus_naturality

add_to_stacks 00W9 "the canonical map `F ⟶ F⁺` is locally surjective"
  CategoryTheory.Presheaf.isLocallySurjective_toPlus

add_to_stacks 00WA "a presheaf is separated when two sections over `U` whose restrictions along
  every arrow of a covering sieve agree are equal" CategoryTheory.Presheaf.IsSeparated

add_to_stacks 00WH "the lift `γ : F^# ⟶ Q` of a map `η : F ⟶ Q` into a sheaf"
  CategoryTheory.sheafifyLift
add_to_stacks 00WH "the lift factors `η` through the canonical map `F ⟶ F^#`"
  CategoryTheory.toSheafify_sheafifyLift
add_to_stacks 00WH "the lift is the unique such factorization" CategoryTheory.sheafifyLift_unique

add_to_stacks 00ZJ "(1) The presheaf `LF` is separated: two sections of `LF` over `X` whose
  restrictions along every arrow of a covering of `X` agree are equal."
  CategoryTheory.GrothendieckTopology.Plus.sep
add_to_stacks 00ZJ "(2) If `F` is separated then `LF` is a sheaf."
  CategoryTheory.GrothendieckTopology.Plus.isSheaf_of_sep
add_to_stacks 00ZJ "(2) If `F` is separated then the map of presheaves `F → LF` is injective on
  the sections over every object." CategoryTheory.GrothendieckTopology.Plus.inj_of_sep
add_to_stacks 00ZJ "(3) If `F` is a sheaf then `F → LF` is an isomorphism."
  CategoryTheory.GrothendieckTopology.isIso_toPlus_of_isSheaf
add_to_stacks 00ZJ "(4) The presheaf `LLF` is always a sheaf."
  CategoryTheory.GrothendieckTopology.Plus.isSheaf_plus_plus

add_to_sga "3 IV 4.3.11" "(i), LP separated" CategoryTheory.GrothendieckTopology.Plus.sep
add_to_sga "3 IV 4.3.11" "(iv), LP a sheaf"
  CategoryTheory.GrothendieckTopology.Plus.isSheaf_of_sep
add_to_sga "3 IV 4.3.11" "(iv), mono part" CategoryTheory.GrothendieckTopology.Plus.inj_of_sep

add_to_sga "4 II 2.1" "separated presheaf" CategoryTheory.Presheaf.IsSeparated

add_to_sga "4 II 3.2" "2)" CategoryTheory.GrothendieckTopology.Plus.sep
add_to_sga "4 II 3.2" "part of 3)" CategoryTheory.GrothendieckTopology.Plus.isSheaf_of_sep
add_to_sga "4 II 3.2" "3) sep ⇒ ℓ(F) mono" CategoryTheory.GrothendieckTopology.Plus.inj_of_sep
add_to_sga "4 II 3.2" "4) (ii) ⇒ (i)" CategoryTheory.GrothendieckTopology.isIso_toPlus_of_isSheaf
