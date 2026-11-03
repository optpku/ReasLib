/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.TensorWithObject.Derived.Functor
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.RHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Enriched
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex.DerivedMap

/-!
# Derived tensor-Hom comparison over an algebra sheaf

This file is the arbitrary-coefficient-ring form of the tensor-Hom comparison.  The source is
derived Hom of right DG modules over `endDGA K`; the target applies derived tensoring with `K` in
both variables and then takes the derived enriched Hom of `O`-module sheaves.  The comparison is
descended from property-(P) representatives, so the public morphism is independent of any chosen
resolution.
-/

@[expose] public section

noncomputable section

universe r u v w z

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory SheafOfModules.CommAlg

namespace SheafOfModules.CommAlg.TensorWithObject.Derived.Hom

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, max u z}]
variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]
variable {O : Sheaf J (CommAlgCat.{w} R)}

namespace Source

end Source

namespace Target

end Target

namespace PropertyP

section WithTargetRHom

end WithTargetRHom

end PropertyP

section WithTargetRHom

-- The localization lift needs a larger elaboration budget in this universe-polymorphic owner;
-- the option is local to construction and does not occur in the public declaration type.

end WithTargetRHom

section InstanceChecks

variable (K : Complex.{r, u, v, w, max u z} O)

end InstanceChecks

section TargetInstanceChecks

variable (K : Complex.{r, u, v, w, max u z} O)

end TargetInstanceChecks

end SheafOfModules.CommAlg.TensorWithObject.Derived.Hom
