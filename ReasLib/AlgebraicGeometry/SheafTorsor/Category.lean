/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.SheafTorsor.Restriction
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import Mathlib.CategoryTheory.Category.Cat

/-!
# The fibered category of torsors under a sheaf of groups

Objects of `𝒢`-Torsors are pairs `(U, ℱ)` with `ℱ` a `𝒢|_U`-torsor on
`(Sch/U)_fppf`. Morphisms are pairs `(f, α)` with `α : f⁻¹ℋ ≅ ℱ` an
isomorphism of `𝒢|_U`-torsors. The forgetful functor sends `(U, ℱ)` to `U`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.SheafTorsors

variable {S : Scheme.{u}}

/-- An object of `𝒢`-Torsors: a scheme over `S` together with a torsor under
the restricted sheaf of groups. -/
structure Obj (𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}) where
  /-- The underlying scheme over `S`. -/
  U : Over S
  /-- The `𝒢|_U`-torsor. -/
  P : Sheaf.Torsor ((restrictGrp U).obj 𝒢)

/-- Assemble an object of `𝒢`-Torsors from a scheme over `S` and a `𝒢|_U`-torsor. -/
def ofTorsor {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}} (U : Over S)
    (P : Sheaf.Torsor ((restrictGrp U).obj 𝒢)) : Obj 𝒢 where
  U := U
  P := P

/-- The constructor of `Obj` stores the supplied scheme. -/
theorem ofTorsor_U {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}} (U : Over S)
    (P : Sheaf.Torsor ((restrictGrp U).obj 𝒢)) : (ofTorsor U P).U = U := rfl

/-- The constructor of `Obj` stores the supplied torsor. -/
theorem ofTorsor_P {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}} (U : Over S)
    (P : Sheaf.Torsor ((restrictGrp U).obj 𝒢)) : (ofTorsor U P).P = P := rfl

/-- A carrier isomorphism over `f` is equivariant if it intertwines the
`𝒢|_U`-actions. -/
def IsEquivariant {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}}
    {ξ ξ' : Obj 𝒢} (f : ξ.U ⟶ ξ'.U)
    (g : (inverseImage f).obj ξ'.P.carrier ≅ ξ.P.carrier) : Prop :=
  ∀ (V : Over ξ.U.left)
    (γ : ((restrictGrp ξ.U).obj 𝒢).obj.obj (op V))
    (x : ((inverseImage f).obj ξ'.P.carrier).obj.obj (op V)),
    g.hom.hom.app (op V) (((inverseImageTorsor f ξ'.P).mulAction V).smul γ x) =
      (ξ.P.mulAction V).smul γ (g.hom.hom.app (op V) x)

/-- A morphism of `𝒢`-Torsors: a map of schemes over `S` and an isomorphism
of `𝒢|_U`-torsors `f⁻¹ℋ ≅ ℱ`. -/
structure Hom {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}} (ξ ξ' : Obj 𝒢) where
  /-- The underlying morphism of schemes over `S`. -/
  f : ξ.U ⟶ ξ'.U
  /-- The isomorphism `f⁻¹ℋ ≅ ℱ` of `𝒢|_U`-torsors. -/
  iso : Sheaf.Torsor.Iso (inverseImageTorsor f ξ'.P) ξ.P

/-- The underlying carrier isomorphism of a morphism of restricted torsors. -/
def Hom.carrierIso {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}} {ξ ξ' : Obj 𝒢}
    (α : Hom ξ ξ') : (inverseImage α.f).obj ξ'.P.carrier ≅ ξ.P.carrier :=
  Sheaf.Torsor.Iso.toCarrierIso α.iso

/-- The carrier isomorphism of a morphism of `𝒢`-Torsors is equivariant. -/
theorem Hom.carrierIso_isEquivariant {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}}
    {ξ ξ' : Obj 𝒢} (α : Hom ξ ξ') : IsEquivariant α.f (Hom.carrierIso α) :=
  (@Iso.hom _ Sheaf.Torsor.category _ _ α.iso).comm

end AlgebraicGeometry.SheafTorsors
