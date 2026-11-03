/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Properties
import StacksCheckRecall

/-!
# Lemma 27.4.6 compatibility entry point

Affineness, base change, and universal-map comparison APIs for relative spectra
are owned by ReasLib.
-/

@[expose] public section

universe u

open scoped AlgebraicGeometry

/- The explicit algebra map carried by a relative-spectrum point. -/
#check
  (AlgebraicGeometry.Scheme.relativeSpectrumUniversalMap :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} (A : S.QcAlgebraUnder)
      {X : AlgebraicGeometry.Scheme.{u}}
      (x : AlgebraicGeometry.Scheme.relativeSpectrumPair A X),
      (AlgebraicGeometry.Scheme.QcAlgebraUnder.forget S).obj A ⟶
        CategoryTheory.Under.mk
          (AlgebraicGeometry.RingedSpace.Hom.commRingSheafPushforwardMap x.1.toShHom))

/- The explicit algebra map carried by a relative-spectrum point over a prescribed morphism. -/
#check
  (AlgebraicGeometry.Scheme.relativeSpectrumUniversalMapOver :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} (A : S.QcAlgebraUnder)
      {X : AlgebraicGeometry.Scheme.{u}} (π : X ⟶ S)
      (x : AlgebraicGeometry.Scheme.relativeSpectrumPair A X) (hxπ : x.1 = π),
      (AlgebraicGeometry.Scheme.QcAlgebraUnder.forget S).obj A ⟶
        CategoryTheory.Under.mk
          (AlgebraicGeometry.RingedSpace.Hom.commRingSheafPushforwardMap π.toShHom))

/- The realization-level affine-preimage property used by Lemma 27.4.6 (1). -/

/- The realization-level base-change property used by Lemma 27.4.6 (2). -/

/- The representability-level universal-map property used by Lemma 27.4.6 (3). -/

/- Lemma 27.4.6 (1): inverse images of affine opens under the relative-spectrum morphism are
affine. -/

/- Lemma 27.4.6 (2): base change of a relative-spectrum model is a relative-spectrum model for
the explicitly specified pulled-back algebra. -/

/- Lemma 27.4.6 (3): the universal algebra map of a relative-spectrum model is an isomorphism. -/

