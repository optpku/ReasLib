/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Groupoid.InFunctors
public import ReasLib.CategoryTheory.Cofibered.Grothendieck
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Inclusion
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Quotient of a groupoid in functors

The assignment `T ↦ (U(T), R(T), s, t, c)` determines a functor `C ⥤ Grpd`. The
quotient `[U/R]` is the Grothendieck construction of the associated category-valued
functor, and the quotient morphism `U ⟶ [U/R]` sends `x ∈ U(T)` to the object
`(T, x)`.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

noncomputable section QuotientData

universe u v w lift

namespace CategoryTheory.Functor

/-- The projection from the Hom-universe lift of a groupoid-valued functor's Grothendieck construction. -/
def groupoidCopresheafProjectionULift {C : Type u} [Category.{v} C]
    (F : C ⥤ Grpd.{w, w}) :
    ULiftHom.{lift} (Grothendieck (F ⋙ Grpd.forgetToCat)) ⥤ C :=
  ULiftHom.down ⋙ Grothendieck.forget (F ⋙ Grpd.forgetToCat)

end CategoryTheory.Functor

namespace CategoryTheory.GroupoidInFunctors

section QuotientGeneral

variable {C : Type u} [Category.{v} C]

end QuotientGeneral

section QuotientFormal

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

end QuotientFormal

end CategoryTheory.GroupoidInFunctors

end QuotientData
