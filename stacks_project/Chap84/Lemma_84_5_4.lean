/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Derived.CohomologyComparison
import StacksCheckRecall

/-! # Lemma 84.5.4: comparison of big and small étale derived cohomology -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open CategoryTheory.Functor.RightDerived
open RingedSite.Hom.ModuleSections.Underlying
open RingedSite.Hom RingedSite.Cocontinuous

universe u

/- Lemma 84.5.4 (1): ordinary derived cohomology on the big étale site over `X` agrees with
the cohomology of the identity inverse image on the small étale site. -/

/- Lemma 84.5.4 (2): module-valued derived cohomology on the big étale site agrees with the
cohomology of the identity pullback on the small étale site. -/

/- Lemma 84.5.4 (3): ordinary derived cohomology on `Y` agrees with small-site cohomology after
the inverse image associated to `f : Y ⟶ X`. -/

/- Lemma 84.5.4 (4): module-valued derived cohomology on `Y` agrees with small-site cohomology
after the derived pullback associated to `f : Y ⟶ X`. -/

/- Lemma 84.5.4 (5): ordinary derived cohomology on the big site over `X` agrees with cohomology
on the small étale site of `Y` after relocalization. -/

/- Lemma 84.5.4 (6): module-valued derived cohomology on the big site over `X` agrees with
cohomology on the small étale site of `Y` after relocalization. -/

