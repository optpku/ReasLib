/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.FinitePresentation

/-!
# Finite presentation with a module over a localization

For a homomorphism `f : A →+* B` of commutative rings, a submonoid `S` of `B`, and a
`Localization S`-module `N`, `RingHom.FinitePresentation.withModuleOverLocalization f S N`
asserts that `B` is finitely presented as an `A`-algebra via `f` and that `N` is finitely
presented as a module over `Localization S`.
-/

@[expose] public section

universe u v w

namespace RingHom.FinitePresentation

/-- A ring homomorphism is of finite presentation together with a finitely presented module
over a localization of its codomain. -/
def withModuleOverLocalization {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) (S : Submonoid B) (N : Type w) [AddCommGroup N]
    [Module (Localization S) N] : Prop :=
  f.FinitePresentation ∧ Module.FinitePresentation (Localization S) N

end RingHom.FinitePresentation
