/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.CotangentComplex.NaiveComparison

/-!
# Explicit comparison with the naive cotangent complex

The standard polynomial resolution of a commutative algebra gives a cochain map
from its cotangent complex to the naive complex of the self-presentation
`A[B] ⟶ B`. In degree zero it is the canonical identification of differentials;
in degree minus one it is induced by the difference of the first two faces;
all other components vanish.

The self-presentation is surjective. Consequently its scalar-extended conormal
module `B ⊗_{A[B]} (I/I²)` canonically represents `I/I²` as a `B`-module.
The construction retains this scalar-extended model rather than identifying it
literally with the underlying `A[B]`-module. Analogous comparisons for ringed
sites require additional identifications with these ring-level models.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex
open Opposite
open AlgebraicTopology
open scoped Simplicial ZeroObject TensorProduct ChangeOfRings

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under
namespace CotangentComplex

open CommRingCat.Under.FreeAlgebra

/-- The canonical self-presentation `A[B] ⟶ B`. -/
abbrev selfHom (A : CommRingCat.{u}) (B : Under A) :
    (functor A).obj B.right ⟶ B :=
  (adjunction A).counit.app B

/-- Unfolding of `selfHom` as the free-forgetful counit. -/
theorem selfHom_eq (A : CommRingCat.{u}) (B : Under A) :
    selfHom A B = (adjunction A).counit.app B := rfl

end CotangentComplex
end CategoryTheory.CommRingCat.Under

open CategoryTheory.CommRingCat.Under
open CategoryTheory.CommRingCat.Under.CotangentComplex
open DerivedCategory.TStructure

namespace Algebra.NaiveCotangent

end Algebra.NaiveCotangent
