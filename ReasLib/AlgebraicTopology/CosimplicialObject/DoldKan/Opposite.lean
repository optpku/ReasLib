/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Opposite model of the alternating coface complex

This module isolates the variance bridge used by the cosimplicial Dold--Kan correspondence.
It identifies the alternating coface complex with the unopposite of the alternating face complex
of the corresponding simplicial object in the opposite category.
-/

@[expose] public section

open CategoryTheory
open AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan

variable {A : Type u} [Category.{v} A] [Preadditive A]

namespace alternatingCoface
namespace opposite

/-- The alternating face complex of the opposite simplicial object, transported back to `A`. -/
@[stacks 019I "opposite-simplicial model of the alternating coface complex"]
abbrev complex :
    CosimplicialObject A ⥤ CochainComplex A ℕ :=
  ((CategoryTheory.cosimplicialSimplicialEquiv A).functor ⋙
      (AlgebraicTopology.alternatingFaceMapComplex Aᵒᵖ)).rightOp ⋙
    HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)

end opposite
end alternatingCoface

end CategoryTheory.CosimplicialObject.DoldKan
