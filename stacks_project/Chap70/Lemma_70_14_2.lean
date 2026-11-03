/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Ideal.Torsion
import StacksCheckRecall

/-!
# Sections annihilated by a finite type ideal on an algebraic space

The ideal-torsion subsheaf is quasi-coherent, and its affine sections and geometric-point
stalks are the corresponding annihilators.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/- Lemma 70.14.2 (1): the ideal-torsion subsheaf is quasi-coherent. -/

/- Lemma 70.14.2 (2): affine sections are annihilated by the ideal sections. -/

/- Lemma 70.14.2 (3): stalk sections are annihilated by the ideal germs. -/

