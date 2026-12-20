/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.RingTheory.Finiteness.Projective

/-! Finite projective representations over Artinian local algebras. -/

@[expose] public section

open CategoryTheory
open Functor
open scoped ChangeOfRings

universe u

variable (Γ Λ k : Type u) [Group Γ] [CommRing Λ] [IsNoetherianRing Λ] [Field k]
  [Algebra Λ k] [Module.Finite Λ k]

/-- A finite projective module over an Artinian local algebra with a `Γ`-action. -/
def GroupRepCat :=
  Σ' base : ArtinianLocalAlgCat Λ k, Σ' module : Type u,
    Σ' addCommGroup : AddCommGroup module,
      Σ' isModule : @Module base.carrier module _ addCommGroup.toAddCommMonoid,
        Σ' _ :
          @Module.FiniteProjective base.carrier module _ addCommGroup.toAddCommMonoid isModule,
          Γ →* @LinearMap.GeneralLinearGroup base.carrier module _
            addCommGroup.toAddCommMonoid isModule

namespace GroupRepCat

variable {Γ Λ k}

/-- The underlying Artinian local algebra of a representation. -/
def base (X : GroupRepCat Γ Λ k) : ArtinianLocalAlgCat Λ k := X.1

/-- The underlying module carrier of a representation. -/
def module (X : GroupRepCat Γ Λ k) : Type u := X.2.1

/-- The stored additive group structure of the representation module. -/
instance addCommGroup (X : GroupRepCat Γ Λ k) : AddCommGroup X.module := X.2.2.1

/-- The stored module structure over the base algebra. -/
instance isModule (X : GroupRepCat Γ Λ k) : Module X.base.carrier X.module := X.2.2.2.1

/-- Finite projectivity of the representation module over its base algebra. -/
theorem finiteProjective (X : GroupRepCat Γ Λ k) :
    Module.FiniteProjective X.base.carrier X.module := X.2.2.2.2.1

/-- The action of the group by invertible linear maps. -/
def rho (X : GroupRepCat Γ Λ k) :
    Γ →* LinearMap.GeneralLinearGroup X.base.carrier X.module := X.2.2.2.2.2

/-- Bundle a base algebra, a finite projective module, and a `Γ`-action. -/
def of (A : ArtinianLocalAlgCat Λ k) (M : Type u)
    [addCommGroup : AddCommGroup M] [isModule : Module A.carrier M]
    (hM : Module.FiniteProjective A.carrier M)
    (ρ : Γ →* LinearMap.GeneralLinearGroup A.carrier M) : GroupRepCat Γ Λ k :=
  ⟨A, M, addCommGroup, isModule, hM, ρ⟩

/-- Finite generation of the underlying module. -/
instance instModuleFinite (X : GroupRepCat Γ Λ k) : Module.Finite X.base.carrier X.module :=
  Module.FiniteProjective.finite X.finiteProjective

/-- Projectivity of the underlying module. -/
instance instModuleProjective (X : GroupRepCat Γ Λ k) :
    Module.Projective X.base.carrier X.module :=
  Module.FiniteProjective.projective X.finiteProjective

noncomputable section

namespace Hom

end Hom

/-- The endomorphism-valued representation associated to `rho`. -/
def toRepresentation (X : GroupRepCat Γ Λ k) :
    Representation X.base.carrier Γ X.module :=
  (Units.coeHom _).comp X.rho

section Forget

variable (Γ Λ k)

/-- The residue representation as an object of the representation category. -/
def ofResidue {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) : GroupRepCat Γ Λ k :=
  of (ArtinianLocalAlgCat.residue Λ k) V (isModule := (inferInstance : Module k V))
    ⟨(inferInstance : Module.Finite k V), (inferInstance : Module.Projective k V)⟩ ρ0

/-- The base of the residue representation. -/
theorem ofResidue_base {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) :
    (ofResidue Γ Λ k ρ0).base = ArtinianLocalAlgCat.residue Λ k := by
  simp [ofResidue, of, base]

end Forget

end

end GroupRepCat
