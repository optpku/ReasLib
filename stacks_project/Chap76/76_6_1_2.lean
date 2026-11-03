/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Grading
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]

/- 76.6.1.2: For an immersion `i : Z ⟶ X` of algebraic spaces there is a canonical
surjective morphism of quasi-coherent graded `𝒪_Z`-algebras
`Sym^*(Hom.conormalSheaf i) ⟶ ConormalAlgebra.total i` which is an isomorphism in
degrees `0` and `1`. -/

