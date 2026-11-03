/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.CategoryTheory.Abelian.Projective.Dimension.Monotone
public import ReasLib.CategoryTheory.Abelian.Projective.Dimension.ShortExact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Syzygies of projective presentations in `ModuleCat`

@stack 00O5

The canonical projective-dimension API lives in an arbitrary abelian category.  This leaf owns
the `ModuleCat` and raw `LinearMap` forms obtained by presenting a module as the target of a
surjection from a projective module.  It deliberately does not choose a projective resolution:
the concrete kernel of the supplied map is the public syzygy representative.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.ModuleCat

variable {R : Type u} [Ring R]

end CategoryTheory.ModuleCat

namespace LinearMap

variable {R : Type u} [Ring R]

end LinearMap
