/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

/- Definition 87.9.1 (1): a sheaf `X` on `(Sch/S)_fppf` is an affine formal algebraic
space when it is isomorphic, as an fppf sheaf, to a directed colimit of affine
objects along thickening transitions, and it satisfies the set-theoretic condition
that there exist objects `U`, `R` of the same fixed site with fppf-sheaf
surjections `U ⟶ X` and `R ⟶ U ×_X U`. -/

/- Definition 87.9.1 (2): a morphism of affine formal algebraic spaces over `S` is a
map of sheaves. -/
section

end
