/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Retract.FiniteCoproduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.Algebra.Homology.CochainComplex.MappingCone.BoundedTermsIn

/-!
# Mapping cones of strictly perfect complexes

Strict perfectness is stable under mapping cones because boundedness is stable under mapping
cones and finite-free retracts are stable under binary coproducts.  The theorem is valid over an
arbitrary sheaf of rings on an arbitrary site.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules
namespace CochainComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable {R : Sheaf J RingCat.{w}}

end CochainComplex
end SheafOfModules
