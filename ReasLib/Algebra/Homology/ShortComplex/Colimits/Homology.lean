/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.ShortComplex.Colimits
public import ReasLib.Algebra.Homology.ShortComplex.DiagramHomology

/-!
# Homology and Exact Colimits of Short Complexes

This file owns the canonical comparison from a colimit of short-complex homology objects to the
homology of the colimit. It also exposes the comparison on cocone legs and the preservation
principles needed by arbitrary downstream diagram shapes.
-/

@[expose] public section

universe v u v' u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type u'} [Category.{v'} J]

namespace ColimitHomology

/-- The canonical isomorphism from the colimit of the homology diagram to the homology of the
colimit of a diagram of short complexes. -/
noncomputable def iso (S : J ⥤ ShortComplex C) [HasColimit S]
    [PreservesColimit S (homologyFunctor C)] :
    colimit (S ⋙ homologyFunctor C) ≅ (colimit S).homology :=
  (preservesColimitIso (homologyFunctor C) S).symm

namespace iso

end iso

end ColimitHomology

end CategoryTheory.ShortComplex
