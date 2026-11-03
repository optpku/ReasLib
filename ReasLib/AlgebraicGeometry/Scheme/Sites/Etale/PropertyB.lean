/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Map

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Property (B): every étale covering after base change along an étale object
admits an étale covering of the base whose pullbacks decompose into pieces
factoring through the original covering. -/
def hasPropertyB {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (V : Y.Etale) (𝒰 : (pullback f V.hom).Cover.{u} (precoverage @Etale)),
    ∃ (𝒱 : V.left.Cover.{u} (precoverage @Etale)),
      ∀ j : 𝒱.I₀,
        ∃ (W : 𝒰.I₀ → Scheme.{u})
          (d : (∐ W) ≅ pullback f (𝒱.f j ≫ V.hom)),
          ∀ i : 𝒰.I₀,
            ∃ (m : W i ⟶ 𝒰.X i),
              m ≫ 𝒰.f i =
                (Sigma.ι W i ≫ d.hom) ≫
                  Scheme.Pullback.baseChangeMap f V.hom (𝒱.f j)

end AlgebraicGeometry
