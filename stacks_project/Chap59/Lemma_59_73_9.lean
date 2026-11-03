/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

/- Lemma 59.73.9 (1): if `f : X ⟶ Y` is a finite and finitely presented morphism of schemes and
`F` is a constructible sheaf of sets on `Xₑₜ`, then `f_* F` is constructible on `Yₑₜ`, where
`f_*` is `(Scheme.smallEtalePullback f).sheafPushforwardContinuous`. -/

/- Lemma 59.73.9 (2): if `f : X ⟶ Y` is a finite and finitely presented morphism of schemes and
`F` is a constructible sheaf of abelian groups on `Xₑₜ`, then `f_* F` is constructible on
`Yₑₜ`, where `f_*` is `(Scheme.smallEtalePullback f).sheafPushforwardContinuous`. -/

/- Lemma 59.73.9 (3): if `f : X ⟶ Y` is a finite and finitely presented morphism of schemes,
`Λ` is Noetherian, and `F` is a constructible sheaf of `Λ`-modules on `Xₑₜ`, then `f_* F` is
constructible on `Yₑₜ`, where `f_*` is
`(Scheme.smallEtalePullback f).sheafPushforwardContinuous`. -/

end CategoryTheory.Sheaf
