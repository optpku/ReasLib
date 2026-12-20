/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.RestrictScalars.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Transitivity for canonical naive cotangent complexes

This leaf specializes target-changing presentation functoriality to the
canonical self-presentations of a tower of commutative rings.  The general
chain-map and parallel-map homotopy mechanisms live in
`Algebra.Extension.NaiveCotangent.RestrictScalars`.
-/

@[expose] public section

open CategoryTheory
open scoped NaiveCotangent

universe u

noncomputable section

namespace Algebra.NaiveCotangent.Transitivity

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

namespace Presentation

/-- The canonical morphism from the self-presentation of `B` over `A` to the
self-presentation of `C` over `B`. -/
@[stacks 07VC "canonical presentation comparison"]
noncomputable def comparison :
    (Generators.self A B).toExtension.Hom (Generators.self B C).toExtension :=
  (Generators.defaultHom
    (Generators.self A B : Generators A B B)
    (Generators.self B C : Generators B C C)).toExtensionHom

/-- The presentation morphism that factors through the coefficient inclusion
`B → B[C]` in the canonical self-presentation of `C` over `B`. -/
@[stacks 07VC "canonical presentation comparison"]
noncomputable def constant :
    (Generators.self A B).toExtension.Hom (Generators.self B C).toExtension :=
  ((Generators.ofComp
      (Generators.self B C : Generators B C C)
      (Generators.self A B : Generators A B B)).comp
    (Generators.toComp
      (Generators.self B C : Generators B C C)
      (Generators.self A B : Generators A B B))).toExtensionHom

end Presentation

end Algebra.NaiveCotangent.Transitivity
