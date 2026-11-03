/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Dominance
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 37.81.3: for the canonical morphism `X.toSpecΓ`, the largest quasi-coherent ideal
sheaf contained in its kernel is zero; if `X` is quasi-compact, its structure-sheaf map is
injective and the morphism is dominant. -/

#check
  (AlgebraicGeometry.instIsDominantToSpecΓOfCompactSpaceCarrierCarrierCommRingCat :
    ∀ {X : AlgebraicGeometry.Scheme.{u}} [CompactSpace X],
      AlgebraicGeometry.IsDominant X.toSpecΓ)
