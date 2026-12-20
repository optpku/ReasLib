/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.Image
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Canonical boundary, cycles, and homology rows

This file packages the canonical morphism from the image of an incoming differential to
cycles.  Its defining computations exhibit the image--cycles--homology row as a short exact
sequence.  The API works for an arbitrary complex shape, so cochain-complex applications use it
directly at the consecutive indices `p` and `p + 1`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- The canonical map from the image of an incoming differential to cycles at its target. -/
noncomputable def imageToCycles (K : HomologicalComplex C c) (i j : ι) :
    image (K.d i j) ⟶ K.cycles j :=
  K.liftCycles (i := j) (image.ι (K.d i j)) (c.next j) rfl
    (CategoryTheory.Limits.image_ι_comp_eq_zero (f := K.d i j) (g := K.d j (c.next j))
      (K.d_comp_d i j (c.next j)))

end HomologicalComplex
