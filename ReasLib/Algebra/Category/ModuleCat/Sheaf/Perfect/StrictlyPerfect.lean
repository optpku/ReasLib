/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.Termwise
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise

/-!
# Strictly perfect complexes of module sheaves

Strict perfectness is the generic bounded-termwise construction specialized to the object
property of being a retract of a finite free module sheaf.  The `ObjectProperty` and its full
subcategory are the canonical owners; the predicate-facing abbreviation keeps theorem surfaces
close to ordinary mathematical language.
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

/-- The object property of bounded complexes whose terms are retracts of finite free module
sheaves. -/
@[stacks 08C4]
def strictlyPerfect : ObjectProperty (_root_.CochainComplex (SheafOfModules.{w} R) ℤ) :=
  _root_.CochainComplex.boundedTermsIn (finiteFreeRetractModuleProperty R)

/-- A complex is strictly perfect when it belongs to `strictlyPerfect`. -/
abbrev IsStrictlyPerfect
    (E : _root_.CochainComplex (SheafOfModules.{w} R) ℤ) : Prop :=
  strictlyPerfect E

/-- Strictly perfect complexes, as a full subcategory. -/
abbrev StrictlyPerfect :=
  (strictlyPerfect (R := R)).FullSubcategory

namespace StrictlyPerfect

/-- The canonical inclusion of strictly perfect complexes. -/
abbrev ι : StrictlyPerfect (R := R) ⥤
    _root_.CochainComplex (SheafOfModules.{w} R) ℤ :=
  ObjectProperty.ι _

end StrictlyPerfect

end CochainComplex
end SheafOfModules
