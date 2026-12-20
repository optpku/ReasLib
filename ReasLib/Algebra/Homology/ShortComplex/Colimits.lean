/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of Short Complexes

Mathlib constructs colimits of short complexes componentwise. This file bundles that cocone as
a `ColimitCocone`, records the canonical comparison with the chosen categorical colimit, and
specializes its legs to short complexes owned in a functor category.
-/

@[expose] public section

universe v u v' u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {J : Type u'} [Category.{v'} J] [HasColimitsOfShape J C]

namespace Colimit

/-- The componentwise colimit cocone of a diagram of short complexes, bundled with its universal
property. -/
noncomputable def cocone (S : J ⥤ ShortComplex C) : ColimitCocone S where
  cocone := ShortComplex.colimitCocone S
  isColimit := ShortComplex.isColimitColimitCocone S

/-- The canonical isomorphism from the chosen colimit of a short-complex diagram to its
componentwise colimit. -/
noncomputable def iso (S : J ⥤ ShortComplex C) :
    colimit S ≅ (ShortComplex.colimitCocone S).pt :=
  colimit.isoColimitCocone (cocone S)

namespace iso

namespace functorEquivalence

end functorEquivalence

end iso

end Colimit

namespace colimitCocone

end colimitCocone

end CategoryTheory.ShortComplex
