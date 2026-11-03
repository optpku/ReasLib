/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Locality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 29.34.2: a scheme morphism is smooth if and only if all maps on sections induced by
compatible affine opens are smooth. -/
@[stacks 01V6] #check
  (AlgebraicGeometry.smooth_iff :
    ∀ {X S : Scheme.{u}} (f : X ⟶ S),
      Smooth f ↔
        ∀ {V : S.Opens}, IsAffineOpen V →
          ∀ {U : X.Opens}, IsAffineOpen U → ∀ e : U ≤ f ⁻¹ᵁ V,
            RingHom.Smooth (f.appLE V U e).hom)

/- A scheme morphism is smooth if and only if the target has an open cover whose pullbacks
have open covers by smooth morphisms. -/

/- A scheme morphism is smooth if and only if the target has an affine open cover whose
pullbacks have affine open covers with smooth induced maps on global sections. -/

/- Restricting a smooth morphism to arbitrary compatible open subschemes preserves
smoothness. -/
#check
  (AlgebraicGeometry.instSmoothResLE :
    ∀ {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
      (e : U ≤ f ⁻¹ᵁ V) [Smooth f],
        Smooth (f.resLE V U e))
