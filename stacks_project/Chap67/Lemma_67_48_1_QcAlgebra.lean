/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Quasicoherent
public import stacks_project.Chap66.Definition_66_29_1_RingedSite
import StacksCheckRecall

/-!
# Quasi-coherent algebras on an algebraic space

This file packages quasi-coherent sheaves of `𝒪_X`-algebras on the small étale site of an
algebraic space `X` as the full subcategory of algebras under the commutative structure sheaf
whose restricted unit module is quasi-coherent.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- The source's quasi-coherent algebra category uses the public canonical structure sheaf. -/

end AlgebraicGeometry.AlgebraicSpace
