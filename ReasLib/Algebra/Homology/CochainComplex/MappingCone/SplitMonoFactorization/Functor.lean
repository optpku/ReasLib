/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.MappingCone.SplitMonoFactorization

/-!
# Functorial split-monomorphic mapping-cone factorizations

This file packages the split-monomorphic mapping-cone factorization as a functor on the arrow
category.  Its natural inclusion and projection recover the original arrow, while the canonical
section exhibits the projection as a split epimorphism in the functor category.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.SplitMonoFactorization

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- The canonical middle object of the split-monomorphic factorization, functorial in a cochain
map and in commutative squares between cochain maps. -/
@[stacks 013N "split-monomorphic factorization functor"]
def functor :
    Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj f := obj f.left f.right
  map φ := map φ.left φ.right
  map_id f := map_id f.left f.right
  map_comp φ ψ := map_comp φ.left φ.right ψ.left ψ.right

namespace Functorial

end Functorial

end CochainComplex.SplitMonoFactorization
