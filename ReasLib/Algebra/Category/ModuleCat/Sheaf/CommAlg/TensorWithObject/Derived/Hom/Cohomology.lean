/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.TensorWithObject.Derived.Hom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.RHom.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.RHom.Cohomology.CommAlg

/-!
# Cohomology of the algebra-sheaf derived tensor-Hom comparison

This leaf applies degreewise cohomology to the coefficient-generic tensor-Hom transformation.
The source and target representability equivalences come from independent derived-Hom owners;
the new API records their natural comparison and its shifted-Hom interpretation.
-/

@[expose] public section

noncomputable section

universe r u v w z g

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory SheafOfModules.CommAlg

namespace SheafOfModules.CommAlg.TensorWithObject.Derived.Hom.Cohomology

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, max u z}]
variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]
variable {O : Sheaf J (CommAlgCat.{w} R)}

section WithTargetRHom

end WithTargetRHom

section WithTargetRHom

section TargetCohomology

variable [IsGrothendieckAbelian.{g}
  (SheafOfModules.CommAlg.Modules.{r, u, v, w, max u z} O)]

end TargetCohomology

section TargetCohomology

variable [IsGrothendieckAbelian.{g}
  (SheafOfModules.CommAlg.Modules.{r, u, v, w, max u z} O)]

end TargetCohomology

end WithTargetRHom

end SheafOfModules.CommAlg.TensorWithObject.Derived.Hom.Cohomology
