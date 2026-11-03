/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Quotient.Classifying
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Quotient.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.SheafComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.PrincipalEquivalence

/-!
# Lemma 95.15.4

The classifying stacks `[B/G]`, `[[B/G]]`, `G`-Torsors, and `𝒢/ℬ`-Torsors
are canonically equivalent over `(Sch/S)_fppf`. If `G ⟶ B` is flat and
locally of finite presentation, they are also equivalent to `G`-Principal.
-/

@[expose] public section

universe u

/- Lemma 95.15.4. The torsor-with-map quotient `[[B/G]]` for the trivial action
on the base is canonically equivalent to `G`-Torsors over `(Sch/S)_fppf`. -/

/- The general quotient comparison, applied to `trivialAction G`, identifies
`[B/G]` with `[[B/G]]` over `(Sch/S)_fppf`. -/

/- The relative-points comparison identifies `G`-Torsors with `𝒢/ℬ`-Torsors. -/

/- If `G ⟶ B` is flat and locally of finite presentation, the canonical
comparison identifies `G`-Torsors with `G`-Principal. -/

