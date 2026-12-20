/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Top-Degree Base Change

This module records the vanishing, projection-formula, and base-change conditions satisfied by
higher direct images in the highest potentially nonzero degree.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HigherDirectImage

variable {X Y : Scheme.{u}}

/-- Higher direct images of every quasicoherent module along `f` vanish in degrees above `d`. -/
def VanishesAbove (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ), d < i →
    IsZero (higherDirectImageModule f.toShHom ℱ i)

/-- Vanishing above `d` persists after every cartesian base change of `f`. -/
def VanishesAboveAfterBaseChange (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ {X' Y' : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y),
    IsPullback g' f' f g → VanishesAbove f' d

/-- After every cartesian base change of `f`, the degree-`d` higher direct image of a
quasicoherent module commutes with every further cartesian base change. -/
def CommutesWithBaseChangeAfterBaseChange (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ {X' Y' : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y),
    IsPullback g' f' f g → ∀ (ℱ' : X'.Modules) [ℱ'.IsQuasicoherent]
      {X'' Y'' : Scheme.{u}} (h' : X'' ⟶ X') (f'' : X'' ⟶ Y'') (h : Y'' ⟶ Y'),
      IsPullback h' f'' f' h →
      IsIsomorphic
        ((Scheme.Modules.pullback h).obj (higherDirectImageModule f'.toShHom ℱ' d))
        (higherDirectImageModule f''.toShHom ((Scheme.Modules.pullback h').obj ℱ') d)

end AlgebraicGeometry.Scheme.HigherDirectImage
