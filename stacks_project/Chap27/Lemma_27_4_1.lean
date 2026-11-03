/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.BaseChange

/-!
# Lemma 27.4.1 compatibility entry point

The relative-spectrum base-change construction, natural comparison, and
pointwise computation API are owned by ReasLib.
-/

@[expose] public section

universe u

open CategoryTheory

/- Lemma 27.4.1: base change of the relative spectrum of a quasi-coherent algebra. -/

#check
  (AlgebraicGeometry.Scheme.relativeSpectrumBaseChangePair :
    {S S' : AlgebraicGeometry.Scheme.{u}} →
      (g : S' ⟶ S) → (A : S.QcAlgebraUnder) →
        (T : AlgebraicGeometry.Scheme.{u}) → Type u)

#check
  (AlgebraicGeometry.Scheme.relativeSpectrumBaseChangeFunctorMap :
    {S S' : AlgebraicGeometry.Scheme.{u}} →
      (g : S' ⟶ S) → (A : S.QcAlgebraUnder) →
        {X Y : AlgebraicGeometry.Scheme.{u}ᵒᵖ} → (a : X ⟶ Y) →
          AlgebraicGeometry.Scheme.relativeSpectrumBaseChangePair g A (Opposite.unop X) →
            AlgebraicGeometry.Scheme.relativeSpectrumBaseChangePair g A (Opposite.unop Y))

#check
  (AlgebraicGeometry.Scheme.RelativeSpectrumPullback :
    {S S' : AlgebraicGeometry.Scheme.{u}} →
      (g : S' ⟶ S) → (A : S.QcAlgebraUnder) → (A' : S'.QcAlgebraUnder) → Type (u + 1))

