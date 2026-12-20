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

public import ReasLib.CategoryTheory.Filtration.GradedPiece

/-! # Comparison of graded pieces with other cokernel presentations -/

@[expose] public section

namespace CategoryTheory.FilteredObject

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasCokernels C]
  {I : Type*} [Category* I] {i j : I} (φ : i ⟶ j) (A : FilteredObject C I)
  {X : C} (π : A.filtration.obj j ⟶ X) (hπ : A.filtration.step φ ≫ π = 0)

/-- Comparison with any other cokernel presentation of a graded piece. -/
@[stacks 0121 "graded-piece comparison isomorphism"]
noncomputable def grMapIsoOfIsColimit (h : IsColimit (CokernelCofork.ofπ π hπ)) :
    (grMap φ).obj A ≅ X :=
  IsColimit.coconePointUniqueUpToIso (grMapIsCokernel φ A) h

@[reassoc (attr := simp)]
lemma grMapπ_grMapIsoOfIsColimit_hom (h : IsColimit (CokernelCofork.ofπ π hπ)) :
    grMapπ φ A ≫ (grMapIsoOfIsColimit φ A π hπ h).hom = π :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (grMapIsCokernel φ A) h WalkingParallelPair.one

end CategoryTheory.FilteredObject
