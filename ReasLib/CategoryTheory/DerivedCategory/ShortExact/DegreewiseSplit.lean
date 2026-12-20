/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Degreewise split short exact triangles in the derived category

This file separates the canonical change-of-functor comparison from the
noncanonical uniqueness-up-to-isomorphism statement for distinguished
triangles.  Only the former is exposed as concrete `Iso` data.
-/

open CategoryTheory
open CategoryTheory.Pretriangulated
open ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.ShortExact

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- The canonical comparison between first passing a degreewise split triangle
to the homotopy category and then applying `Qh`, and applying `Q` directly. -/
@[stacks 0154]
noncomputable def degreewiseSplitImageIso
    {S : ShortComplex (CochainComplex 𝒜 ℤ)}
    (σ : ∀ n, (S.map (HomologicalComplex.eval 𝒜 (up ℤ) n)).Splitting) :
    _root_.DerivedCategory.Qh.mapTriangle.obj
        (CochainComplex.trianglehOfDegreewiseSplit S σ) ≅
      _root_.DerivedCategory.Q.mapTriangle.obj
        (CochainComplex.triangleOfDegreewiseSplit S σ) :=
  (Functor.mapTriangleCompIso
      (HomotopyCategory.quotient 𝒜 (up ℤ)) _root_.DerivedCategory.Qh).symm.app _ ≪≫
    (Functor.mapTriangleIso (_root_.DerivedCategory.quotientCompQhIso 𝒜)).app _

end CategoryTheory.DerivedCategory.ShortExact
