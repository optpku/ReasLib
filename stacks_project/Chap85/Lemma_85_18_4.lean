/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.CartesianDerivedEquivalence

/-!
# Lemma 85.18.4

Let `C` be a site with equalizers and fibre products, let `O_C` be a sheaf of
rings, and let `K` be a hypercovering. If `A` is the weak Serre subcategory of
cartesian `O`-modules on `((C / K)_total, O)`, then `La^*` defines an
equivalence `D⁺(O_C) ≌ D_A⁺(O)` with quasi-inverse `Ra_*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite     overMap)

-- Local instance justification (defeq pin): `Hom.moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; `Plus.ι` and `modulePullbackDerived`/`modulePushforwardDerived` must share that same derived-category instance.

variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]

/- Lemma 85.18.4
Canonical derived pullback identifies bounded-below ambient modules with bounded-below
total-site modules having cartesian cohomology, with derived pushforward as quasi-inverse. -/

end RingedSite.Localization.AtSimplicialSR
