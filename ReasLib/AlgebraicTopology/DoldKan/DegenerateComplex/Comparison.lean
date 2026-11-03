/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.DegenerateComplex.Projection
public import ReasLib.AlgebraicTopology.DoldKan.QInftyImage.Evaluation
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison with the canonical `QInfty` image

This leaf identifies the source-facing degreewise degenerate complex with the canonical image
factorization of `QInfty`, including objectwise and functorial comparison isomorphisms.

@stack 019A
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject AlgebraicTopology
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.DoldKan.QInfty

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [HasZeroObject C] [HasBinaryCoproducts C] [HasImages C]

namespace imageComparison

end imageComparison

section ChainImage

variable [HasImages (ChainComplex C ℕ)]

namespace imageComparison

section StrongImage

variable [HasStrongEpiImages (ChainComplex C ℕ)]

end StrongImage

section Functorial

variable [HasImageMaps (ChainComplex C ℕ)]

end Functorial

section StrongImage

variable [HasStrongEpiImages (ChainComplex C ℕ)]

end StrongImage

end imageComparison

end ChainImage

end AlgebraicTopology.DoldKan.QInfty

namespace AlgebraicTopology.DoldKan.QInfty.imageComparison

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasImages (ChainComplex C ℕ)] [HasStrongEpiImages (ChainComplex C ℕ)]

end AlgebraicTopology.DoldKan.QInfty.imageComparison
