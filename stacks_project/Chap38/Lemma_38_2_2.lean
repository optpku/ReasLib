/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.StalkPullback

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 38.2.2: for a commutative square of schemes with étale horizontal maps, the
induced morphism after base change by `S'.fromSpecStalk s'` is étale. -/

