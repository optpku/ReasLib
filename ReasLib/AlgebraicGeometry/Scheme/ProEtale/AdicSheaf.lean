/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Connected.Basic
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import ReasLib.Topology.Stratification.Partition
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ModulePullback
public import ReasLib.CategoryTheory.Sites.LocallyIsomorphic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant.AdicCompletion

/-!
# Constructible and adic sheaves of Λ-modules on the pro-étale site
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

variable {X : Scheme.{u}} {Λ : Type w} [CommRing Λ] [IsNoetherianRing Λ]
variable [HasWeakSheafify (topology X) (ModuleCat.{w} Λ)]
variable [∀ U : X.ProEt, HasWeakSheafify ((topology X).over U) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{w} Λ),
  (baseChange f).op.HasLeftKanExtension P]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify (topology Y) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  HasWeakSheafify ((topology Y).over U) (ModuleCat.{w} Λ)]

variable (I : Ideal Λ) (F : Sheaf (topology X) (ModuleCat.{w} Λ))

/-- A sheaf of `Λ`-modules on `X_proétale` is adic lisse when it is
locally isomorphic to `underline{M}^∧ = lim_n underline{M / I^n M}` for some `I`-adically
complete `Λ`-module `M` with `M / I M` finite. -/
class IsAdicLisse [IsNoetherianRing Λ]
    (I : Ideal Λ) (F : Sheaf (topology X) (ModuleCat.{w} Λ)) : Prop where
  /-- There exists a complete finite-reduction model whose completed constant sheaf is locally
  isomorphic to `F`. -/
  existsModel :
    ∃ (M : ModuleCat.{w} Λ),
      IsAdicComplete I M ∧
        Module.Finite Λ (M ⧸ (I • (⊤ : Submodule Λ M))) ∧
          Sheaf.IsLocallyIsomorphic F (ConstantSheaf.AdicCompletion.ofModule (topology X) I M)

end AlgebraicGeometry.Scheme.ProEt
