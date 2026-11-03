/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.FiniteEtaleExtension
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteEtaleExtension
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open RingedSpace
open scoped AlgebraicGeometry ENat

noncomputable section

universe u

/- Lemma 58.21.5 (1): for an open immersion `j : U ⟶ X` of locally Noetherian schemes
with depth at least two on the complement and a finite étale `π : V ⟶ U`, the
pushforward algebra is reflexive and coherent. -/

/- Lemma 58.21.5 (2): the relative spectrum of the pushforward algebra has a finite
structure morphism, restricts to `π` over `U`, has depth at least two off that open,
and is unique up to the compatible relative-spectrum isomorphism. -/

/- Lemma 58.21.5 (3): for a finite relative-spectrum realization, étaleness at a
point is equivalent to stalkwise flatness at that point. -/

/- Lemma 58.21.5 (4): for a finite realization, the structure morphism is étale
exactly when the associated algebra module is finite locally free. -/

/- Lemma 58.21.5 (5): the pushforward algebra and its relative spectrum are
compatible with flat base change of locally Noetherian schemes. -/

/- Lemma 58.21.5 (6): enlarging the open over which the finite étale cover is
given yields a unique compatible relative-spectrum extension after restriction. -/

