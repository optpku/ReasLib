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

public import ReasLib.CategoryTheory.Filtration.Basic

/-! # Filtered maps raising the filtration -/

@[expose] public section

namespace CategoryTheory.FilteredObject.Hom

open Opposite

variable {C : Type*} [Category* C] {X Y : FilteredObject C ℤᵒᵖ}

/-- A map that sends each step `p` into step `p+r`. -/
@[stacks 012N "morphism raising a filtration"]
def RaisesFiltrationBy (f : X ⟶ Y) (r : ℤ) : Prop :=
  ∀ p : ℤ, (Y.subobject (op (p + r))).Factors (X.filtration.ι.app (op p) ≫ f.hom)

namespace RaisesFiltrationBy

variable {f : X ⟶ Y} {r : ℤ}

/-- The map from the source step to the shifted target step. -/
@[stacks 012N "shifted filtration-stage map"]
noncomputable def stageMap (hf : f.RaisesFiltrationBy r) (p : ℤ) :
    X.filtration.obj (op p) ⟶ Y.filtration.obj (op (p + r)) :=
  ((Subobject.mk_factors_iff _ _).1 (hf p)).choose

@[reassoc (attr := simp)]
lemma stageMap_ι (hf : f.RaisesFiltrationBy r) (p : ℤ) :
    hf.stageMap p ≫ Y.filtration.ι.app (op (p + r)) = X.filtration.ι.app (op p) ≫ f.hom :=
  ((Subobject.mk_factors_iff _ _).1 (hf p)).choose_spec

end RaisesFiltrationBy
end CategoryTheory.FilteredObject.Hom
