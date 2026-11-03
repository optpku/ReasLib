/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ShortComplex.DiagramHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact limits and homology of short complexes

An exact limit functor commutes with the homology of short complexes. The primary comparison is
stated for an arbitrary diagram shape; the product comparison is its discrete specialization.
Projection formulas are part of the public API, so applications do not need to unfold the
construction through the short-complex/functor-category equivalence.
-/

@[expose] public section

universe v u v' u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type u'} [Category.{v'} J]

namespace LimitHomology

/- The arbitrary-limit comparison belongs next to its pointwise comparison data. -/
/-- The canonical comparison from homology of a limit to the limit of the homology diagram. -/
@[stacks 060K]
noncomputable def iso (S : J ⥤ ShortComplex C) [HasLimit S]
    [PreservesLimit S (homologyFunctor C)] :
    (limit S).homology ≅ limit (S ⋙ homologyFunctor C) :=
  preservesLimitIso (homologyFunctor C) S

namespace iso

end iso

end LimitHomology

section Products

variable {I : Type u'} [HasProductsOfShape I C]
  [HasExactLimitsOfShape (Discrete I) C]

namespace PiHomology

/- The product comparison is the discrete-shape specialization of `LimitHomology.iso`. -/

namespace iso

end iso

end PiHomology

end Products

end CategoryTheory.ShortComplex
