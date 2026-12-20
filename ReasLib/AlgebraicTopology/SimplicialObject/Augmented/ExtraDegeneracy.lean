/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.FromZero
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Simplicial homotopy equivalences from extra degeneracies

Mathlib's `SimplicialObject.Augmented.ExtraDegeneracy` owns the contraction data. This file
packages that data as the ReasLib simplicial `HomotopyEquiv`, so downstream constructions can
retain the chosen section and homotopy instead of proving only a proposition-valued consequence.
-/

@[expose] public section

open Opposite
open scoped Simplicial

universe u v u' v'

namespace CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy

variable {C : Type u} [Category.{v} C]

namespace app

variable {D : Type u'} [Category.{v'} D]
variable {X : SimplicialObject.Augmented (C ⥤ D)}
variable (ed : ExtraDegeneracy X) (A : C)

end app

/-- An extra degeneracy packages the augmentation and its canonical section as a simplicial
homotopy equivalence. -/
@[stacks 08ND "simplicial homotopy equivalence from an extra degeneracy"]
def simplicialHomotopyEquiv {X : SimplicialObject.Augmented C} (ed : ExtraDegeneracy X) :
    SimplicialObject.HomotopyEquiv X.left
      ((SimplicialObject.const C).obj X.right) where
  hom := X.hom
  inv := ed.section_
  hom_inv_id := SimplicialObject.Homotopic.of_homotopy ed.homotopy
  inv_hom_id := SimplicialObject.Homotopic.of_eq ed.section_comp_hom

end CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy
