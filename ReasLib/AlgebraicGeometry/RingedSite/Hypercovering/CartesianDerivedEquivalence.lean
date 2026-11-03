/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.ModuleDescent
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.CartesianDerivedEquivalence

/-!
# Bounded-below cartesian derived equivalence of an object hypercovering

Derived augmentation pullback identifies bounded-below modules on a localized
ringed site with bounded-below modules having cartesian cohomology on the total
site of a hypercovering. Derived augmentation pushforward is its quasi-inverse.
-/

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

end RingedSite.Hypercovering
