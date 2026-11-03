/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSite

/-!
# The double square of ringed topoi induced by base change of `C_{B/A}`

A commutative square of rings induces identity-on-topoi change-of-rings maps `h` and `f`,
the map `g` of the functor `u`, and two commutative squares of ringed topoi.
-/

@[expose] public section

open CategoryTheory
open RingedSite.Cotangent
open RingedSite.ToposHom
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace RingedSite.Cotangent.Functoriality

variable {A A' B B' : CommRingCat.{u}}
variable {α : A ⟶ B} {ρ : A ⟶ A'} {β : A' ⟶ B'} {φ : B ⟶ B'}

variable (sq : CommSq ρ α β φ)

end RingedSite.Cotangent.Functoriality
