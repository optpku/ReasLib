/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Pullback
import StacksCheckRecall

open CategoryTheory Limits

universe u

/- 78.11.5.1: The map `(pr₀, c ∘ (i, 1))` identifies `pullback G.t G.t` with
`pullback G.s G.t`. Here pr₀ is `pullback.fst` and pr₁ is `pullback.snd`;
composition takes the later arrow first. The checks below record the forward map,
its projection and composition identities, and the two lower-left pullback squares. -/

