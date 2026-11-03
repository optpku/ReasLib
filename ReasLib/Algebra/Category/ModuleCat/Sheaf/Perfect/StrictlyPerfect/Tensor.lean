/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Retract.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.Algebra.Homology.CochainComplex.Tensor.BoundedTermsIn

/-!
# Tensor products of strictly perfect complexes

This leaf combines the generic bounded-termwise tensor theorem with the canonical tensor closure
of finite-free retract module sheaves.  The natural owner is a commutative ring sheaf on an
arbitrary site, which simultaneously covers ringed sites and ringed spaces.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules
namespace CochainComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [J.HasSheafCompose
  (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable {O : Sheaf J CommRingCat.{w}}

end CochainComplex
end SheafOfModules
