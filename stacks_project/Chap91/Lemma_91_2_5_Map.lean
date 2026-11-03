/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.SquareZero.Functoriality

/-!
# Functoriality of naive Ext¹ along algebra maps and coefficient maps

Postcomposition along a coefficient map M →ₗ[B] N, and the composite of
restriction of scalars along B → C with precomposition by NL_{B/A} → NL_{C/A},
act on the source Ext¹ cokernel `extOneNaiveCotangent`.
-/

@[expose] public section

noncomputable section

universe u

open Algebra Algebra.Generators Algebra.Extension

namespace RingHom.SquareZeroExtension

section Precomp

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

#check (RingHom.SquareZeroExtension.extOneNaiveCotangent_precomp :
    (Generators.self A B).toExtension.Cotangent →ₗ[B]
      (Generators.self A C).toExtension.Cotangent)

end Precomp

section Map

variable {A B M N : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

#check (RingHom.SquareZeroExtension.extOneNaiveCotangent_map :
    (M →ₗ[B] N) → extOneNaiveCotangent A B M → extOneNaiveCotangent A B N)

end Map

section Comap

#check (RingHom.SquareZeroExtension.extOneNaiveCotangent_comap :
    ∀ (B : Type u) {A C N : Type u}
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [AddCommGroup N] [Module C N] [Module B N] [IsScalarTower B C N],
    extOneNaiveCotangent A C N → extOneNaiveCotangent A B N)

end Comap

end SquareZeroExtension

end RingHom
