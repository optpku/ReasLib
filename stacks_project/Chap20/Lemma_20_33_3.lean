/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Ext.Single
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProductBaseChange
public import stacks_project.Chap20.Lemma_20_33_1
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.ComposableArrows
open CategoryTheory.Limits
open CategoryTheory.Preadditive
open CategoryTheory.Pretriangulated
open TopologicalSpace
open scoped DerivedExt
open scoped Pretriangulated.Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

open OpenSubspace.Restriction

section

variable {X : RingedSpace.{u}}

-- Local declaration justification (source-local notation): these abbreviations expose the
-- canonical derived functors while keeping the Mayer--Vietoris Hom sequence legible.
local notation "DModX" => ModuleDerived X

/- Domain-style sampling for Lemma 20.33.3:
- primary domain: the exact segment on represented Hom groups obtained from the two-open
  Mayer-Vietoris distinguished triangle in `D(𝒪_X)`;
- sampled owner declarations:
  `moduleDerived_mayerVietoris_distinguishedTriangle`,
  `moduleRestrictionToOpenDerived`,
  `derivedBetween`,
  `derivedCompIso`,
  `Functor.homologySequenceComposableArrows₅_exact`,
  `triangleOpEquivalence`;
- best owner abstraction:
  `source-facing`: the exact Mayer-Vietoris Hom segment whose middle maps are the source-facing
    restriction and overlap-difference maps, written directly in the theorem statement below;
  `core/canonical`: the Chapter 20 restriction owners
    `moduleRestrictionToOpenDerived`, `derivedBetween`,
    `derivedCompIso`, together with the canonical represented-Hom exactness
    owner `Functor.homologySequenceComposableArrows₅_exact`;
  `bridge/view`: the theorem-local distinguished-triangle and edge-formula hypotheses identifying
    the displayed source-facing sequence with the canonical represented-Hom exact segment of a
    Mayer-Vietoris distinguished triangle.

Primitive data vs derived API:
- primitive data: the opens `U, V`, the derived objects `E, F`, the Mayer-Vietoris triangle
  maps `α`, `β`, `δ`, and the source-facing boundary morphism `δHom`;
- derived API: the theorem-level displayed restriction and overlap-difference maps for the
  source-facing segment, together with the theorem-level exactness witness induced from the
  canonical represented-Hom exact segment of a distinguished triangle.
 -/

-- Proof sketch: choose the lower-shriek Mayer-Vietoris triangle from
-- `moduleDerived_mayerVietoris_distinguishedTriangle`, build the explicit comparison isomorphism
-- above from the adjunction identifications of lower-shriek morphisms with restricted morphisms,
-- and transport exactness from the canonical represented-Hom segment of the distinguished triangle.

end

end AlgebraicGeometry.RingedSpace
