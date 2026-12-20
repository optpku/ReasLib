/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Flat
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.IdealPower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic completion of a constant sheaf

For an ideal `I` of a commutative ring `R`, the completed constant sheaf is
the inverse limit of the constant quotient sheaves `R / I ^ n`.  This file
exposes both its `R`-module and commutative-ring realizations, the canonical
map from the constant ring sheaf, and the reduction modulo `I` comparison.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory.ConstantSheaf

variable {C : Type u} [Category.{v} C]
variable {R : Type w} [CommRing R]

namespace AdicCompletion

namespace Module

variable (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]

/-- Lemma 18.42.4 (093M), module completion: the completed constant
`R`-module sheaf `lim n, (R / I ^ n)̲`. -/
@[stacks 093M "module completion"]
abbrev sheaf (I : Ideal R) : Sheaf J (ModuleCat.{w} R) :=
  limit (constantIdealPowerQuotientSheafSystem J I)

/-- Sections of the completed constant sheaf over `U`. -/
abbrev sections (I : Ideal R) (U : C) : ModuleCat.{w} R :=
  (sheaf J I).obj.obj (op U)

/-- Sections of the constant quotient sheaf `(R / I)̲` over `U`. -/
abbrev quotientSections (I : Ideal R) (U : C) : ModuleCat.{w} R :=
  (constantIdealQuotientSheaf J I).obj.obj (op U)

/-- The inverse system `n ↦ (R / I ^ n)̲(U)` of section modules. -/
abbrev sectionSystem (I : Ideal R) (U : C) :
    ℕᵒᵖ ⥤ ModuleCat.{w} R :=
  constantIdealPowerQuotientSheafSystem J I ⋙
    sheafToPresheaf J (ModuleCat.{w} R) ⋙
      (evaluation Cᵒᵖ (ModuleCat.{w} R)).obj (op U)

/-- Evaluation commutes with the inverse limit defining the completed
constant sheaf. -/
noncomputable def sectionsIsoLimit
    (I : Ideal R) (U : C) :
    sections J I U ≅ limit (sectionSystem J I U) :=
  preservesLimitIso
    (sheafToPresheaf J (ModuleCat.{w} R) ⋙
      (evaluation Cᵒᵖ (ModuleCat.{w} R)).obj (op U))
    (constantIdealPowerQuotientSheafSystem J I)

/-- Projection of completed sections onto the first nontrivial quotient
stage `(R / I)̲(U)`. -/
abbrev toQuotient (I : Ideal R) (U : C) :
    sections J I U ⟶ quotientSections J I U :=
  (limit.π (constantIdealPowerQuotientSheafSystem J I) (op 1)).hom.app (op U)

/-- Completed sections reduced modulo `I`, as a bundled `R`-module. -/
abbrev reduction (I : Ideal R) (U : C) : ModuleCat.{w} R :=
  ModuleCat.of R
    ((sections J I U) ⧸ (I • (⊤ : Submodule R (sections J I U))))

end Module

namespace Ideal

variable (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]

end Ideal

namespace Ring

variable (J : GrothendieckTopology C) [HasWeakSheafify J CommRingCat.{w}]

/-- Lemma 18.42.4 (093M), adic algebra: the completed constant commutative
ring sheaf `lim n, (R / I ^ n)̲`. -/
@[stacks 093M "adic algebra"]
abbrev sheaf (I : Ideal R) : Sheaf J CommRingCat.{w} :=
  limit (constantIdealPowerQuotientRingSheafSystem J I)

end Ring

namespace Ring

section Flat

variable {S : Type max u v} [CommRing S]
variable (J : GrothendieckTopology C)
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v} RingCat.{max u v})]

end Flat

end Ring

end AdicCompletion

end CategoryTheory.ConstantSheaf
