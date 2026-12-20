/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact

/-!
# Pure projective and pure injective modules

Over a commutative ring, pure projective modules are those for which `Hom(P, -)` takes
universally exact short complexes to short exact complexes. Pure injective modules satisfy
the dual condition: `Hom(-, I)` gives a short exact complex with the arrows reversed.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- An `R`-module is pure projective when its covariant represented Hom functor sends every
universally exact short complex to a short exact complex. -/
def PureProjective (P : ModuleCat.{v} R) : Prop :=
  ∀ S : ShortComplex (ModuleCat.{v} R), S.UniversallyExact →
    (S.map (preadditiveCoyonedaObj P)).ShortExact

/-- An `R`-module is pure injective when its contravariant represented Hom functor sends every
universally exact short complex to a short exact complex in the reverse direction. -/
def PureInjective (I : ModuleCat.{v} R) : Prop :=
  ∀ S : ShortComplex (ModuleCat.{v} R), S.UniversallyExact →
    (S.op.map (preadditiveYonedaObj I)).ShortExact

end ModuleCat
