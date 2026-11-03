/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.CartesianDerivedEquivalence

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Hypercovering

open SemiRepresentableFamily
  (OverSite     overMap)

-- Local instance justification (defeq pin): `Hom.moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; `Plus.ι` and `La^*`/`Ra_*` must share that same derived-category instance.

variable (U : X) 
variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]

/- Lemma 85.20.4
Derived augmentation pullback is an equivalence from bounded-below modules on
`X.localization U` to bounded-below total-site modules with cartesian cohomology,
with quasi-inverse given by derived augmentation pushforward. -/

end RingedSite.Hypercovering
