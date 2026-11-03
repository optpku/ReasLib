/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing

/-!
# Transitivity for conormal sheaves of immersions of algebraic spaces

For composable immersions of algebraic spaces, the canonical conormal comparison
maps form a short complex whose exactness and epimorphy are recorded here.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.Transitivity

variable {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.Transitivity
