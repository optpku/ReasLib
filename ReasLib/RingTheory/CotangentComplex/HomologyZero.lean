/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Degree-zero homology of cotangent complexes

The canonical augmentation of the standard-resolution cotangent complex identifies its
zeroth cohomology with the module of Kähler differentials. The inverse is induced by the
homology classes of differentials of universal free-algebra generators.
-/

@[expose] public section

open CategoryTheory
open HomologicalComplex
open Opposite
open AlgebraicTopology
open scoped Simplicial

noncomputable section

universe u

namespace CategoryTheory.CommRingCat.Under
namespace CotangentComplex

end CotangentComplex
end CategoryTheory.CommRingCat.Under

namespace Algebra.CotangentComplex

open CommRingCat.Under.CotangentComplex

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The comparison from the categorical Kähler module of `algebraMap A B` to the
ambient module of Kähler differentials `Ω[B⁄A]`. -/
def kaehlerOfAlgebraMap :
    CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap A B)) ⟶
      ModuleCat.of B Ω[B⁄A] :=
  ModuleCat.Derivation.desc
    (ModuleCat.Derivation.mk fun b ↦ KaehlerDifferential.D A B b)

/-- `kaehlerOfAlgebraMap` sends the universal derivation to the ambient universal
derivation. -/
theorem kaehlerOfAlgebraMap_d (b : B) :
    kaehlerOfAlgebraMap A B (CommRingCat.KaehlerDifferential.d b) =
      KaehlerDifferential.D A B b := by
  exact ModuleCat.Derivation.desc_d
    (M := ModuleCat.of B Ω[B⁄A]) (f := CommRingCat.ofHom (algebraMap A B))
    (ModuleCat.Derivation.mk (fun b : B ↦ KaehlerDifferential.D A B b)) b

section

open scoped ModuleCat.Algebra

end

end Algebra.CotangentComplex
