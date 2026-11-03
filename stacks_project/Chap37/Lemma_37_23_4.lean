/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay.Slicing

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Lemma 37.23.4: a locally finitely presented morphism that is Cohen--Macaulay
at a fibrewise closed point admits a regular immersion through that point whose
composite to the base is flat, locally finitely presented, and locally
quasi-finite, with set-theoretic fibre equal to that point. -/

