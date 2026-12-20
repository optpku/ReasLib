/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.SemiFree

@[expose] public section

/-!
# Stages of Semi-Free Filtrations as Subobjects

This leaf records the ambient-subobject presentation of stages in a semi-free
filtration.  It is independent of the compactness and derived-category
arguments that use finite subfiltrations.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CochainComplex.SemiFreeFiltration

variable {A : Type u} [Ring A]

/-- The `n`th stage of a semi-free filtration, regarded as a subobject of the ambient complex. -/
noncomputable def stageSubobject {P : ModuleCat.DGMod A}
    (F : SemiFreeFiltration P) (n : ℕ) [Mono (F.coconeApp n)] : Subobject P :=
  Subobject.mk (F.coconeApp n)

/-- The underlying object of `stageSubobject F n` is canonically the original filtration stage. -/
noncomputable def stageSubobjectIso {P : ModuleCat.DGMod A}
    (F : SemiFreeFiltration P) (n : ℕ) [Mono (F.coconeApp n)] :
    Subobject.underlying.obj (F.stageSubobject n) ≅ F.stage n :=
  Subobject.underlyingIso (F.coconeApp n)

/-- The quotient map from the next stage subobject to the raw successive quotient. -/
noncomputable def stageQuotientMap {P : ModuleCat.DGMod A}
    (F : SemiFreeFiltration P) (n : ℕ) [Mono (F.coconeApp (n + 1))] :
    Subobject.underlying.obj (F.stageSubobject (n + 1)) ⟶ cokernel (F.inclusion n) :=
  (F.stageSubobjectIso (n + 1)).hom ≫ cokernel.π (F.inclusion n)

end CochainComplex.SemiFreeFiltration
