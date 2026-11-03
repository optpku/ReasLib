/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.FiniteTypeGeneration
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.RingTheory.FiniteType
public import stacks_project.Chap66.Definition_66_3_1_Separation
public import stacks_project.Chap66.Definition_66_5_1_QuasiCompact
public import stacks_project.Chap67.Lemma_67_48_1_QcAlgebra

/-!
# Finite-type quasi-coherent subalgebras

On a quasi-compact quasi-separated algebraic space, every quasi-coherent `𝒪_X`-algebra is
the directed colimit of its finite-type quasi-coherent subalgebras. Finite type is tested on
affine étale objects via `RingHom.FiniteType` of the structure-map components.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

end AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder
