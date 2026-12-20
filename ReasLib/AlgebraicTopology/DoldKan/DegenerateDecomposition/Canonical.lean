/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.QInftyImage
public import ReasLib.AlgebraicTopology.DoldKan.Normalized
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import ReasLib.CategoryTheory.Limits.BinaryBiproduct.Functor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical image decomposition of the Dold--Kan complex

This leaf owns the decomposition of the alternating-face complex into the normalized Moore
complex and the image of the complementary `QInfty` projector.  The degreewise degenerate
presentation and its comparison with this image are provided by sibling leaves.

@stack 019A
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.DoldKan

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace QInfty

namespace decomposition

/-- The canonical map from the alternating-face complex to its normalized and projector-image
coordinates. -/
@[stacks 019A "canonical normalized-projector-image decomposition map"]
noncomputable def hom (U : SimplicialObject A) : K[U] ⟶ N[U] ⊞ QInfty.image U :=
  biprod.lift (PInftyToNormalizedMooreComplex U) (QInfty.toImage U)

/-- The canonical map reconstructing the alternating-face complex from its normalized and
projector-image coordinates. -/
@[stacks 019A "canonical normalized-projector-image reconstruction map"]
noncomputable def inv (U : SimplicialObject A) : N[U] ⊞ QInfty.image U ⟶ K[U] :=
  biprod.desc (inclusionOfMooreComplexMap U) (QInfty.fromImage U)

end decomposition

namespace decomposition

end decomposition

end QInfty

end AlgebraicTopology.DoldKan
