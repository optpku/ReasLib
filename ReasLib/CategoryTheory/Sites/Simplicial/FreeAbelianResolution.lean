/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import ReasLib.CategoryTheory.Functor.FreeAbelianYoneda
public import ReasLib.Topology.Category.TopCat.DiagramOpens

/-!
# Free abelian resolution of a simplicial diagram of spaces

The whole stages of a simplicial topological space represent free abelian presheaves on
its category of diagram opens. Their alternating-face complex is augmented over ℤ.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicTopology HomologicalComplex
open scoped Simplicial

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject.ZariskiResolution

/-- The whole stage `X_n`, viewed as a diagram open of `X`. -/
def stageTop (X : SimplicialObject TopCat.{u}) (n : SimplexCategory) :
    TopCat.DiagramOpens X := TopCat.DiagramOpens.ofOpens X (op n) ⊤

/-- The constant integer-valued presheaf on the category of diagram opens of `X`. -/
abbrev constantInteger (X : SimplicialObject TopCat.{u}) :
    (TopCat.DiagramOpens X)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  (Functor.const (TopCat.DiagramOpens X)ᵒᵖ).obj (AddCommGrpCat.of ℤ)

end CategoryTheory.SimplicialObject.ZariskiResolution
