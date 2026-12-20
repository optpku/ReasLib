/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise Homology of Short Complexes in Functor Categories

This file identifies the homology of a short complex in a functor category with the diagram
obtained by taking homology pointwise. The construction is independent of whether the diagram
will subsequently be used with a limit or a colimit.
-/

@[expose] public section

universe v u v' u'

open CategoryTheory

noncomputable section

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type u'} [Category.{v'} J]

namespace DiagramHomology

/-- The canonical pointwise comparison between homology in a functor category and homology of
the corresponding short complex at one diagram index. -/
noncomputable def componentIso (S : ShortComplex (J ⥤ C)) (j : J) :
    S.homology.obj j ≅
      (((functorEquivalence J C).functor.obj S).obj j).homology :=
  (S.mapHomologyIso ((evaluation J C).obj j)).symm

namespace componentIso

end componentIso

end DiagramHomology

end CategoryTheory.ShortComplex
