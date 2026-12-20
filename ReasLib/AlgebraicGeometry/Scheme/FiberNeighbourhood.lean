/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Infinitesimal neighbourhoods of a fibre

For a morphism `f : X ⟶ Y` and a point `y`, the infinitesimal neighbourhood
`scheme f y n` is the fibre product `Spec(𝒪_{Y,y} ⧸ m_y^{n+1}) ×_Y X`. This is
`X_{n+1}`, so `n = 0` recovers the ordinary fibre `X_y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace FiberNeighbourhood

variable {X Y : Scheme.{u}}

/-- The quotient ring `𝒪_{Y,y} ⧸ m_y^{n+1}` of the stalk at `y`. -/
abbrev quotientRing (y : Y) (n : ℕ) : Type u :=
  Y.presheaf.stalk y ⧸ maximalIdeal (Y.presheaf.stalk y) ^ (n + 1)

/-- The spectrum of the infinitesimal quotient `𝒪_{Y,y} ⧸ m_y^{n+1}`. -/
abbrev quotientSpec (y : Y) (n : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (quotientRing y n))

/-- The canonical morphism `c_{n+1} : Spec(𝒪_{Y,y} ⧸ m_y^{n+1}) ⟶ Y`. -/
def toBase (y : Y) (n : ℕ) : quotientSpec y n ⟶ Y :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal (Y.presheaf.stalk y) ^ (n + 1)))) ≫
    Y.fromSpecStalk y

/-- The infinitesimal neighbourhood `X_{n+1} = Spec(𝒪_{Y,y} ⧸ m_y^{n+1}) ×_Y X`. -/
def scheme (f : X ⟶ Y) (y : Y) (n : ℕ) : Scheme.{u} :=
  pullback f (toBase y n)

/-- The canonical morphism `i_{n+1} : X_{n+1} ⟶ X` from an infinitesimal neighbourhood. -/
def ι (f : X ⟶ Y) (y : Y) (n : ℕ) : scheme f y n ⟶ X :=
  pullback.fst f (toBase y n)

/-- The structure morphism `f_{n+1} : X_{n+1} ⟶ Spec(𝒪_{Y,y} ⧸ m_y^{n+1})`. -/
def toSpec (f : X ⟶ Y) (y : Y) (n : ℕ) : scheme f y n ⟶ quotientSpec y n :=
  pullback.snd f (toBase y n)

/-- The pullback sheaf `ℱ_{n+1} = i_{n+1}^* ℱ` on an infinitesimal neighbourhood. -/
def sheaf (f : X ⟶ Y) (F : X.Modules) (y : Y) (n : ℕ) : (scheme f y n).Modules :=
  (Scheme.Modules.pullback (ι f y n)).obj F

/-- The quotient transition `𝒪_{Y,y} ⧸ m_y^{n+2} ⟶ 𝒪_{Y,y} ⧸ m_y^{n+1}`. -/
def quotientStep (y : Y) (n : ℕ) :
    quotientRing y (n + 1) →+* quotientRing y n :=
  Ideal.Quotient.factorPow (maximalIdeal (Y.presheaf.stalk y)) (Nat.le_succ (n + 1))

/-- The ring identification `𝒪_{Y,y} ⧸ m_y = κ(y)` used at stage `n = 0`. -/
def residueQuotientEquiv (y : Y) :
    quotientRing y 0 ≃+* IsLocalRing.ResidueField (Y.presheaf.stalk y) :=
  Ideal.quotEquivOfEq (pow_one (maximalIdeal (Y.presheaf.stalk y)))

end FiberNeighbourhood
end AlgebraicGeometry.Scheme.Hom
