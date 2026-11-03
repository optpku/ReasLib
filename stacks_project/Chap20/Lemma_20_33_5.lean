/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap20.Lemma_20_33_2
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.AlongDerived

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open TopologicalSpace
open AlgebraicGeometry
open scoped RingedSpace.Hom RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

open OpenSubspace.Pushforward

section

variable {X Y : RingedSpace.{u}}
variable (f : X ⟶ Y)

/- Domain-style sampling for Lemma 20.33.5:
- primary domain: relative Mayer-Vietoris distinguished triangles for derived direct image on
  ringed spaces;
- sampled owner declarations:
  `ringedSpaceModule_derivedMayerVietoris_triangle`,
  `OpenSubspace.Pushforward.alongDerived`,
  `modulePushforwardDerivedMayerVietorisToBiprod`,
  `modulePushforwardDerivedMayerVietorisDifference`,
  `OpenSubspace.Pushforward.derivedUnit`,
  `OpenSubspace.Pushforward.derivedRestriction`,
  `moduleDerivedPushforward`,
  `Triangle.mk`;
- best owner abstraction:
  `source-facing`: the functorial relative Mayer-Vietoris restriction and overlap-difference
    natural transformations for `Rf_*`, together with the resulting distinguished triangle;
  `core/canonical`: the ReasLib owner
    `ringedSpaceModule_derivedMayerVietoris_triangle`,
    `OpenSubspace.Pushforward.alongDerived`,
    `modulePushforwardDerivedMayerVietorisToBiprod`,
    `modulePushforwardDerivedMayerVietorisDifference`,
    `OpenSubspace.Pushforward.derivedUnit`,
    `OpenSubspace.Pushforward.derivedRestriction`, and the ReasLib
    derived-pushforward owner `moduleDerivedPushforward f` written as `R(f)_*`;
  `bridge/view`: none; the theorem uses the canonical owners directly.

Primitive-vs-derived split:
- primitive data: the morphism `f : X ⟶ Y` and the opens `U, V ⊆ X`;
- derived API: the source-facing relative Mayer-Vietoris distinguished triangle theorem below,
  whose first two displayed morphisms are built from the canonical derived restriction maps.

Source/core/bridge triage:
- `source-facing`: the functorial relative Mayer-Vietoris triangle for `R(f)_*`, whose first two
  displayed morphisms are the biproduct of the canonical derived restriction maps to `U` and `V`
  and their overlap-difference map to `U ∩ V`;
- `core/canonical`: `ringedSpaceModule_derivedMayerVietoris_triangle`,
  `OpenSubspace.Pushforward.alongDerived`,
  `modulePushforwardDerivedMayerVietorisToBiprod`,
  `modulePushforwardDerivedMayerVietorisDifference`,
  `OpenSubspace.Pushforward.derivedUnit`,
  `OpenSubspace.Pushforward.derivedRestriction`,
  `moduleDerivedPushforward`, and `R(f)_*`;
- `bridge/view`: none.
-/

-- Proof sketch: start from the chapter-owned Mayer-Vietoris distinguished triangle on
-- `ModuleDerived X` from Lemma `20.33.2` and apply the exact functor `R(f)_*`. This yields the
-- three relative terms in the canonical owner form `OpenSubspace.Pushforward.alongDerived f W`.
-- The first two displayed morphisms are the canonical biproduct of the derived restriction maps
-- to `U` and `V` and their overlap-difference map, so only the connecting morphism remains
-- existential.

end

end AlgebraicGeometry.RingedSpace
