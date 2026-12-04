/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsModuleSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AcyclicAugmentedComparison
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite

/-!
# Inputs for Hom cohomology with roots of unity

This module reexports the coefficient setup for sheaves of roots of unity,
comparison inputs for augmented cochain complexes and injective resolutions,
and finite locally constant sheaves. The étale setup uses a positive integer
`n` invertible in the base field and finite-type locally constant sheaves
of modules over the lifted ring `ℤ/nℤ`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualRootsHomCohomology
variable {k : Type u} [Field k] (X : SchemeOverField k)
variable (n : ℕ) (hpos : 0 < n) (hn : IsUnit (n : k))
variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [X.left.smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)) AddCommGrpCat.{u + 1})]
variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)))]
variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)))]
variable [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)))
variable [hF : Sheaf.IsFiniteTypeLocallyConstantModule F]

include hpos hn hF

omit hpos hn hF

end ActualRootsHomCohomology
