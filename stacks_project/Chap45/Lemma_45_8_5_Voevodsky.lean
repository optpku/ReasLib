/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.ExteriorProduct.SelfPower

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

universe u

/- Lemma 45.8.5 (Voevodsky): for two rational points on a geometrically irreducible
smooth projective scheme over `k`, every sufficiently large self exterior power of
their degree-zero Chow-class difference has finite additive order. -/

