/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.RingTheory.RingHom.SquareZero

/-!
# Base change of a scheme and a module along morphisms over `Spec(Λ)`

For `w : W ⟶ Spec(Λ)` and `T ⟶ Spec(Λ)`, the base change is `W_T = T ×_{Spec(Λ)} W` and the
pullback module `F_T`, together with the affine specialisation `T = Spec(A)` and the
first-order thickening `W_A ⟶ W_{A'}` induced by a square-zero surjection `A' → A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.GlobalSections

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of Λ))

/-- The base change `W_T = T ×_S W`. -/
def baseChange (T : Over (Spec (CommRingCat.of Λ))) : Scheme.{u} :=
  pullback T.hom w

/-- The projection `W_T ⟶ T`. -/
def baseChangeFst (T : Over (Spec (CommRingCat.of Λ))) : baseChange w T ⟶ T.left :=
  pullback.fst T.hom w

/-- The projection `W_T ⟶ W`. -/
def baseChangeSnd (T : Over (Spec (CommRingCat.of Λ))) : baseChange w T ⟶ W :=
  pullback.snd T.hom w

/-- The morphism `W_{T'} ⟶ W_T` induced by a morphism `T' ⟶ T` over `S`. -/
def baseChangeMap {T T' : Over (Spec (CommRingCat.of Λ))} (f : T' ⟶ T) :
    baseChange w T' ⟶ baseChange w T :=
  pullback.map T'.hom w T.hom w f.left (𝟙 W) (𝟙 (Spec (CommRingCat.of Λ)))
    ((Category.comp_id T'.hom).trans (Over.w f).symm)
    ((Category.comp_id w).trans (Category.id_comp w).symm)

variable (F : W.Modules)

/-- The pullback module `F_T` of `F` to `W_T`. -/
def modulePullback (T : Over (Spec (CommRingCat.of Λ))) : (baseChange w T).Modules :=
  (Scheme.Modules.pullback (baseChangeSnd w T)).obj F

/-- The affine base change `W_A` of `W` along `Spec(A) ⟶ Spec(Λ)`. -/
abbrev affineBaseChange (A : Type u) [CommRing A] [Algebra Λ A] : Scheme.{u} :=
  baseChange w (Scheme.OverSpec.affine (CommRingCat.ofHom (algebraMap Λ A)))

/-- The affine pullback module `F_A` of `F` to `W_A`. -/
abbrev affineModulePullback (A : Type u) [CommRing A] [Algebra Λ A] :
    (affineBaseChange w A).Modules :=
  modulePullback w F (Scheme.OverSpec.affine (CommRingCat.ofHom (algebraMap Λ A)))

end AlgebraicGeometry.GroupoidsOver.GlobalSections
