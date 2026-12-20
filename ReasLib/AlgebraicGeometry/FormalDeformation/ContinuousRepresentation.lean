/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.RingTheory.Finiteness.Projective
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue

/-!
# Continuous GL-representations over Artinian local algebras

The total category of triples `(A, M, ρ)` with `A` in `ArtinianLocalAlgCat`,
`M` a finite projective `A`-module, and a homomorphism
`ρ : Γ →* LinearMap.GeneralLinearGroup A M` that is continuous for the discrete
topology on `GL`, together with the forgetful projection to `ArtinianLocalAlgCat`.
-/

@[expose] public section

open CategoryTheory
open Functor

universe u

variable (Γ Λ k : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k] [Module.Finite Λ k]

/-- Continuity of `ρ : Γ →* LinearMap.GeneralLinearGroup R M` when `GL` is discrete,
encoded as local constancy of the underlying map. -/
def ContinuousRep.IsContinuousDiscrete {Γ R M : Type u}
    [Group Γ] [TopologicalSpace Γ] [Semiring R] [AddCommMonoid M] [Module R M]
    (ρ : Γ →* LinearMap.GeneralLinearGroup R M) : Prop :=
  IsLocallyConstant fun γ ↦ ρ γ

/-- A finite projective `A`-module with a discrete-continuous `GL`-valued action of a
topological group `Γ`, for `A` an Artinian local `Λ`-algebra with residue identification
to `k`. -/
def ContinuousRep :=
  Σ' base : ArtinianLocalAlgCat Λ k,
    Σ' module : ModuleCat base.carrier,
      Σ' finiteProjective : Module.FiniteProjective base.carrier module,
        Σ' ρ : Γ →* LinearMap.GeneralLinearGroup base.carrier module,
          ContinuousRep.IsContinuousDiscrete ρ

namespace ContinuousRep

variable {Γ Λ k}

/-- The underlying object of `ArtinianLocalAlgCat Λ k` in a representation. -/
def base (X : ContinuousRep Γ Λ k) : ArtinianLocalAlgCat Λ k := X.1

/-- The underlying bundled module in a representation. -/
def module (X : ContinuousRep Γ Λ k) : ModuleCat X.base.carrier := X.2.1

/-- The stored finite-projectivity proof of a representation module. -/
def finiteProjective (X : ContinuousRep Γ Λ k) :
    Module.FiniteProjective X.base.carrier X.module := X.2.2.1

/-- The stored `Γ`-valued general-linear representation. -/
def ρ (X : ContinuousRep Γ Λ k) :
    Γ →* LinearMap.GeneralLinearGroup X.base.carrier X.module := X.2.2.2.1

/-- The stored continuity proof for the discrete general-linear representation. -/
def continuous_ρ (X : ContinuousRep Γ Λ k) : IsContinuousDiscrete X.ρ := X.2.2.2.2

/-- Bundle a finite projective module with a discrete-continuous `GL`-valued `Γ`-action
over an object of `ArtinianLocalAlgCat`. -/
def of (A : ArtinianLocalAlgCat Λ k) (M : ModuleCat A.carrier)
    (hM : Module.FiniteProjective A.carrier M)
    (ρ : Γ →* LinearMap.GeneralLinearGroup A.carrier M)
    (hρ : IsContinuousDiscrete ρ) : ContinuousRep Γ Λ k := ⟨A, M, hM, ρ, hρ⟩

/-- Finite generation of the underlying module. -/
@[reducible]
def moduleFinite (X : ContinuousRep Γ Λ k) :
    Module.Finite X.base.carrier X.module :=
  Module.FiniteProjective.finite X.finiteProjective

/-- Projectivity of the underlying module. -/
@[reducible]
def moduleProjective (X : ContinuousRep Γ Λ k) :
    Module.Projective X.base.carrier X.module :=
  Module.FiniteProjective.projective X.finiteProjective

noncomputable section

namespace Hom

end Hom

end

section Forget

variable (Γ Λ k)

end Forget

section Residue

variable (Γ Λ k)

/-- A `k`-module is a module over the residue object of `ArtinianLocalAlgCat`. -/
instance instModuleResidueCarrier {V : Type u} [AddCommGroup V] [Module k V] :
    Module (ArtinianLocalAlgCat.residue Λ k).carrier V :=
  inferInstanceAs (Module k V)

end Residue

end ContinuousRep
