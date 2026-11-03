/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Affine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 29.11.3 (1): a morphism of schemes is affine if and only if the target admits an
affine open cover whose pullback pieces are affine. -/
@[stacks 01S8] #check
  (@AlgebraicGeometry.isAffineHom_iff_exists_affineOpenCover :
    ∀ {X S : Scheme.{u}} (f : X ⟶ S),
      IsAffineHom f ↔
        ∃ 𝒰 : S.AffineOpenCover.{u},
          ∀ i : 𝒰.I₀, IsAffine ((𝒰.openCover.pullback₁ f).X i))

/- Lemma 29.11.3 (2): a morphism of schemes is affine if and only if it is isomorphic over the
target to a relative spectrum of a quasi-coherent algebra sheaf. -/

/- Lemma 29.11.3 (3): for an affine morphism, the canonical morphism to the relative spectrum
of the pushed-forward structure sheaf is an isomorphism. -/

