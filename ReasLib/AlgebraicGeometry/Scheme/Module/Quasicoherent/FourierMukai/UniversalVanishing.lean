/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.BaseChange
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver

/-!
# Triple fiber products for Fourier–Mukai kernels

For schemes `T`, `X`, and `Y` over `Spec R`, `triplePullback` forms
`(T ×_{R} X) ×_{R} Y`. The maps `pr12`, `pr23`, and `pr13` project
to `T ×_{R} X`, `X ×_{R} Y`, and `T ×_{R} Y` respectively.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R] {X Y T : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of R)) (y : Y ⟶ Spec (CommRingCat.of R))
variable (t : T ⟶ Spec (CommRingCat.of R))

/-- The iterated fiber product `T ×_R X ×_R Y`, modeled as
`(T ×_R X) ×_R Y`. -/
noncomputable def triplePullback : Scheme.{u} :=
  Limits.pullback (Limits.pullback.snd t x ≫ x) y

/-- The projection `pr₁₂ : T ×_R X ×_R Y ⟶ T ×_R X`. -/
noncomputable def pr12 : triplePullback x y t ⟶ Limits.pullback t x :=
  Limits.pullback.fst (Limits.pullback.snd t x ≫ x) y

/-- The projection `pr₂₃ : T ×_R X ×_R Y ⟶ X ×_R Y`. -/
noncomputable def pr23 : triplePullback x y t ⟶ Limits.pullback x y :=
  pullbackMapFst x y (Limits.pullback.snd t x)

/-- The projection `pr₁₃ : T ×_R X ×_R Y ⟶ T ×_R Y`. -/
noncomputable def pr13 : triplePullback x y t ⟶ Limits.pullback t y :=
  Limits.pullback.map (Limits.pullback.snd t x ≫ x) y t y
    (Limits.pullback.fst t x) (𝟙 Y) (𝟙 _)
    ((Category.comp_id (Limits.pullback.snd t x ≫ x)).trans
      (Limits.pullback.condition (f := t) (g := x)).symm)
    ((Category.id_comp y).trans (Category.comp_id y).symm)

section

variable [HasInjectiveResolutions (triplePullback x y t).Modules]

end

variable [HasInjectiveResolutions (Limits.pullback x y).Modules]
variable [HasInjectiveResolutions (triplePullback x y t).Modules]

end AlgebraicGeometry.Scheme.QCoh
