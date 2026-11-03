/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalSpectrum.CompletionAlong

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.AlgebraicSpace TopologicalSpace
open AlgebraicGeometry.AffineFormalAlgebraicSpace

universe u

/- Lemma 87.33.4: An adic morphism from the formal spectrum of a complete local
Noetherian `S`-algebra to the completion along a closed subset with quasi-compact
open complement corresponds to a unique morphism from its spectrum whose
inverse image of the subset is the closed point. -/

