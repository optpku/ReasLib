/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.IntegralPushforward
import StacksCheckRecall

/-!
# Exactness of small étale abelian pushforward along integral morphisms

For an integral morphism of algebraic spaces, the small étale abelian
direct image is exact, and the higher direct images vanish in positive degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 69.4.1 (1): let `S` be a scheme. Let `f : X ⟶ Y` be an integral morphism of
algebraic spaces over `S` (for example a finite morphism). Then
`sheafPushforwardAbelian f : Sheaf (smallEtaleTopology X) AddCommGrpCat ⥤
Sheaf (smallEtaleTopology Y) AddCommGrpCat` is an exact functor. -/

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `Functor.rightDerived` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 69.4.1 (2): let `S` be a scheme. Let `f : X ⟶ Y` be an integral morphism of
algebraic spaces over `S` (for example a finite morphism), and let `F` be an abelian
sheaf on the small étale site of `X`. Then `higherDirectImage f F p` is zero for
`0 < p`. -/

