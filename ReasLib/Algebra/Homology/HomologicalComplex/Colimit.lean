/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import ReasLib.Algebra.Homology.ShortComplex.Colimits.Homology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology and Exact Colimits

This file owns the shape-independent comparison between homology of a colimit
and the colimit of homology.  Resolution towers, filtrations, and telescopes
can use the same preservation instance and canonical comparison formulas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe t w' w v u

namespace HomologicalComplex

section Comparison

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
  [CategoryWithHomology A]
variable {ι : Type t} {c : ComplexShape ι}
variable {J : Type w} [Category.{w'} J]

/-- Taking the three consecutive terms at a degree preserves colimits, with descent supplied
by the three evaluation functors. -/
noncomputable instance shortComplexFunctor_preservesColimitsOfShape
    [HasColimitsOfShape J A] (i : ι) :
    PreservesColimitsOfShape J (shortComplexFunctor A c i) where
  preservesColimit :=
    { preserves := fun hc ↦ ⟨ShortComplex.isColimitOfIsColimitπ _
        (isColimitOfPreserves (eval A c (c.prev i)) hc)
        (isColimitOfPreserves (eval A c i) hc)
        (isColimitOfPreserves (eval A c (c.next i)) hc)⟩ }

/-- The canonical isomorphism from the colimit of homology objects to the
homology of a colimit, whenever the relevant homology functor preserves that
colimit. -/
noncomputable def homologyColimitIso (T : J ⥤ HomologicalComplex A c) (i : ι)
    [HasColimit T] [PreservesColimit T (homologyFunctor A c i)] :
    colimit (T ⋙ homologyFunctor A c i) ≅ (colimit T).homology i :=
  (preservesColimitIso (homologyFunctor A c i) T).symm

end Comparison

section Exact

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {ι : Type t} {c : ComplexShape ι}
variable {J : Type w} [Category.{w'} J]

end Exact

end HomologicalComplex
