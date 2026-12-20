/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.SerreFunctor.Structure
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Compatibility of Serre functor isomorphisms

`SerreFunctor.IsCompatible` expresses when a natural isomorphism between the
underlying functors of two Serre functors preserves their duality pairings.
Postcomposing a morphism into `S(X)` with the comparison at `X` gives a morphism
into `S'(X)` with the same pairing against every morphism from `X` to its source.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.SerreFunctor

variable {T : Type u} [Category.{v} T] [Preadditive T]

/-- A natural isomorphism between Serre functors is compatible when it preserves their
Hom-duality pairings. -/
def IsCompatible {k : Type w} [Field k] [Linear k T]
    (S S' : SerreFunctor k T)
    (e : S.toEquivalence.functor ≅ S'.toEquivalence.functor) : Prop :=
  ∀ (X Y : T) (f : X ⟶ Y) (h : Y ⟶ Functor.obj S.toEquivalence.functor X),
    S.pairing X Y f h = S'.pairing X Y f (h ≫ (e.app X).hom)

end CategoryTheory.SerreFunctor

end
