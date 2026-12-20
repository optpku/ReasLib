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

public import ReasLib.CategoryTheory.Filtration.GradedPieces
public import ReasLib.CategoryTheory.GradedObject.Instances

/-! # Evaluation maps and additivity of the associated graded functor -/

@[expose] public section

namespace CategoryTheory.FilteredObject

open Limits

variable {C : Type*} [Category* C] {I : Type*} [Category* I]

/-- The inclusions of the steps are natural in the filtered object. -/
@[stacks 0121 "stage inclusion", simps]
def evalToForget (i : I) : eval (C := C) i ⟶ forget where
  app A := A.filtration.ι.app i
  naturality _ _ f := f.comm i

/-- The step map as a natural transformation between evaluation functors. -/
@[stacks 0121 "stage comparison", simps]
def evalMap {i j : I} (f : i ⟶ j) : eval (C := C) i ⟶ eval j where
  app A := A.filtration.step f
  naturality _ _ φ := (step_natTrans_app φ f).symm

@[simp]
lemma evalMap_id (i : I) : evalMap (C := C) (𝟙 i) = 𝟙 (eval i) := by
  ext
  simp

@[simp, reassoc]
lemma evalMap_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    evalMap (C := C) f ≫ evalMap g = evalMap (f ≫ g) := by
  ext
  simp

@[simp, reassoc]
lemma evalMap_evalToForget {i j : I} (f : i ⟶ j) :
    evalMap (C := C) f ≫ evalToForget j = evalToForget i := by
  ext
  simp

instance [Preadditive C] [HasCokernels C] : (grGraded (C := C)).Additive where
  map_add := by intros; funext p; exact (gr p).map_add

end CategoryTheory.FilteredObject
