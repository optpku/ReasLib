/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Functoriality
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.ExtraDegeneracy
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transitivity of cotangent complexes

For compatible commutative algebras `A → B → C`, the canonical cotangent maps form a
triangle in the derived category of `C`-modules. Its first vertex is the derived scalar
extension of the cotangent complex of `B` over `A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex Opposite AlgebraicTopology ComplexShape
open CochainComplex CochainComplex.HomComplex
open CommRingCat.Under.FreeAlgebra
open scoped Simplicial CategoryTheory.IteratedEndofunctor

noncomputable section

universe u

namespace Algebra.CotangentComplex

/-- The initial algebra maps to its free-algebra comonad image. -/
private def initialCoalgebra (B : CommRingCat.{u}) :
    Under.mk (𝟙 B) ⟶ (comonadFunctor B).obj (Under.mk (𝟙 B)) :=
  Under.homMk ((comonadFunctor B).obj (Under.mk (𝟙 B))).hom

private def initialCounitSplit (B : CommRingCat.{u}) :
    SplitEpi ((CommRingCat.Under.PolynomialResolution.comonad B).ε.app
      (Under.mk (𝟙 B))) where
  section_ := initialCoalgebra B
  id := (Under.mkIdInitial (X := B)).hom_ext _ _

end Algebra.CotangentComplex
