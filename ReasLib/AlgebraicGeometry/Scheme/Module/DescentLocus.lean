/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Descent loci for finite locally free modules

For a module `E` on a scheme over `S`, `RepresentsDescentLocus` specifies what it
means for a morphism `Z ⟶ S` to represent the locus where `E` descends. A map
`T ⟶ S` factors through `Z` exactly when the pullback of `E` to the base-changed
scheme is isomorphic to the pullback of a finite locally free module on `T`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A morphism `j : Z ⟶ S` represents the locus where the module `E` descends along
`f : X ⟶ S` if, after every base change `g : T ⟶ S`, factoring through `j` is
equivalent to the pullback of `E` being pulled back from a finite locally free module on `T`. -/
def RepresentsDescentLocus {X S Z : Scheme.{u}}
    (f : X ⟶ S) (E : X.Modules) (j : Z ⟶ S) : Prop :=
  ∀ {T : Scheme.{u}} (g : T ⟶ S),
    Nonempty (Over.mk g ⟶ Over.mk j) ↔
      ∃ (N : T.Modules) (_ : N.IsFiniteLocallyFree),
        Nonempty
          ((Scheme.Modules.pullback (pullback.snd f g)).obj N ≅
            (Scheme.Modules.pullback (pullback.fst f g)).obj E)

end AlgebraicGeometry.Scheme.Modules
