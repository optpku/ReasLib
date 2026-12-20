/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberIntegral

/-!
# Weightings of locally quasi-finite morphisms

This module defines integer-valued weightings using fibre integrals after
étale base change and restriction to a finite open subscheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- An integer-valued function on the source of a locally quasi-finite morphism is a
weighting if its fibre integral is locally constant on every finite open restriction
after étale base change. -/
def IsWeighting {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
    (w : X → ℤ) : Prop :=
  ∀ {V : Scheme.{u}} (g : V ⟶ Y) [Etale g] (U : (pullback f g).Opens)
      [IsFinite (U.ι ≫ pullback.snd f g)],
    IsLocallyConstant
      ((U.ι ≫ pullback.snd f g).fiberIntegral
        ⟨(U.ι ≫ pullback.snd f g).tendsto_cofinite_cofinite⟩
        (fun u : U ↦ w ((U.ι ≫ pullback.fst f g) u)))

end AlgebraicGeometry.Scheme.Hom
