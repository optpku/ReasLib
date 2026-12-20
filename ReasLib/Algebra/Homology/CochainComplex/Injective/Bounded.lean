/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Fixed
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded complexes of injective objects

@stack 0A5S

This file packages a cochain complex supported in a fixed interval and injective in every degree.
The bundled owner makes its bounds and injectivity available to instance search, so derived-category
consumers do not have to reconstruct these canonical facts with local instances.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- Complexes supported in `[a, b]` whose terms are injective objects. -/
@[stacks 0A5S "bounded injective representative"]
def injectiveIn (a b : ℤ) : ObjectProperty (CochainComplex C ℤ) :=
  (strictlyGE C a ⊓ strictlyLE C b) ⊓ termsIn (isInjective C)

/-- The full subcategory of cochain complexes of injectives supported in `[a, b]`. -/
@[stacks 0A5S "bounded injective representatives"]
abbrev InjectiveIn (a b : ℤ) :=
  (injectiveIn C a b).FullSubcategory

namespace InjectiveIn

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The canonical inclusion of fixed-amplitude injective complexes. -/
abbrev ι (a b : ℤ) : InjectiveIn C a b ⥤ CochainComplex C ℤ :=
  ObjectProperty.ι _

end InjectiveIn

end CochainComplex
