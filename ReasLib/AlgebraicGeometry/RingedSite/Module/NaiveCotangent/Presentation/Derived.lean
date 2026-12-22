/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Map

/-!
# Derived-category presentation models of the naive cotangent complex

This file keeps a polynomial presentation visible while exposing presentation independence at the
derived-category level. Explicit comparison morphisms belong to the functorial presentation API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf

noncomputable section

universe c v w

namespace SheafOfModules
namespace RingedSite
namespace NaiveCotangent
variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable {A : Sheaf J CommRingCat.{w}} {B : Under A}

namespace Presentation

/-- The map from a chosen free presenting algebra to the canonical free presenting algebra,
obtained by sending each chosen generator to its canonical bracket. -/
noncomputable def toCanonicalMiddle
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    FreeAlgebra.underlying A E ⟶ FreeAlgebra.Presentation.underlying A B :=
  (FreeAlgebra.evaluation (FreeAlgebra.Presentation.obj A B) E
    (α ≫ FreeAlgebra.Presentation.generator A B)).right

variable [HasDerivedCategory (SheafOfModules (Sheaf.ringSheafOfComm B.right))]

end Presentation

end NaiveCotangent
end RingedSite
end SheafOfModules
-- The complex terms and differential are explicit; only their Prop-valued laws may use `sorryAx`.
