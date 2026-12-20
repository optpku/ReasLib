/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally ringed sheaves on a site

This file owns the site-theoretic notion of a locally ringed commutative-ring sheaf.  The
definition is independent of any presentation of a ringed topos and keeps the two mathematical
conditions separate: local unit dichotomy and local nontriviality.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Every local section is locally either a unit or has unit complement. -/
@[stacks 04ES "local unit dichotomy"]
class LocalUnitDichotomy (𝒪 : Sheaf J CommRingCat.{w}) : Prop where
  local_unit_dichotomy (U : C) (f : 𝒪.obj.obj (op U)) :
    ∃ S : J.Cover U, ∀ I : S.Arrow,
      IsUnit ((𝒪.obj.map I.f.op).hom f) ∨
        IsUnit (1 - (𝒪.obj.map I.f.op).hom f)

section LocallyRinged

variable [HasWeakSheafify J (Type (max u v))]
variable [J.HasSheafCompose (forget CommRingCat.{max u v})]

/-- The underlying type-valued sheaf of a commutative-ring sheaf. -/
abbrev underlyingType (𝒪 : Sheaf J CommRingCat.{max u v}) :
    Sheaf J (Type (max u v)) :=
  (sheafCompose J (forget CommRingCat.{max u v})).obj 𝒪

end LocallyRinged

end CategoryTheory.Sheaf
