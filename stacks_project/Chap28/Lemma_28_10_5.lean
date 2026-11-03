/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Artinian.Decomposition
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/-
Lemma 28.10.5: A locally Noetherian scheme of dimension zero is the disjoint union, indexed by
all of its points, of the spectra of its Artinian local stalk rings.
-/

#check
  (AlgebraicGeometry.stalkSpectrumCoproduct :
    AlgebraicGeometry.Scheme.{u} → AlgebraicGeometry.Scheme.{u})

#check
  (AlgebraicGeometry.stalkSpectrumCoproductTo :
    ∀ X : AlgebraicGeometry.Scheme.{u},
      AlgebraicGeometry.stalkSpectrumCoproduct X ⟶ X)

#check
  (AlgebraicGeometry.stalkSpectrumCoproductTo_def :
    ∀ X : AlgebraicGeometry.Scheme.{u},
      AlgebraicGeometry.stalkSpectrumCoproductTo X =
        CategoryTheory.Limits.Sigma.desc (fun x : X ↦ X.fromSpecStalk x))

