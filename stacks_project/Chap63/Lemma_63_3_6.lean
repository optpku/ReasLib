/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Compactification
import StacksCheckRecall

/-!
# Compactification of underived étale lower shriek
-/

open CategoryTheory
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

universe u

/- Lemma 63.3.6 (1): Compact-support pushforward factors canonically through
extension by zero along an open immersion into a proper scheme. -/

/- Lemma 63.3.6 (2): For the proper structure morphism, compact-support
pushforward is ordinary pushforward, giving the second canonical identification. -/

