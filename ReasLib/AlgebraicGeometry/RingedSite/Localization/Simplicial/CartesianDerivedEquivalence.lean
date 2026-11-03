/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Cartesian

/-!
# Bounded-below cartesian derived equivalence of a hypercovering

If `K` is a hypercovering of the terminal presheaf, the derived inverse image `La^*`
implements an equivalence `D⁺(O_C) ≌ D_A⁺(O)` with quasi-inverse `Ra_*`, where `A` is
the weak Serre subcategory of cartesian `O`-modules on `((C / K)_total, O)`.

The maps `La^*` and `Ra_*` are the ToposHom derived module functors of `toAmbient`,
namely `modulePullbackDerived` and `modulePushforwardDerived`.
-/

-- Local declaration justification (metaprogramming implementation): Exposed natural
-- isomorphisms retain private canonical components and private naturality laws.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure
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

end RingedSite.Localization.AtSimplicialSR
