/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Derived

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

open OpenSubspace.Restriction

section

variable {X : RingedSpace.{u}}

-- Local declaration justification (source-local notation): these abbreviations keep the
-- Mayer--Vietoris formulas readable while naming only canonical shared derived functors.
local notation "DModX" => DerivedCategory (RingedSpace.Modules X)

/- Domain-style sampling for Lemma 20.33.1:
- primary domain: Mayer-Vietoris distinguished triangles in `D(\mathcal O_X)` for restriction to
  opens followed by extension by zero;
- sampled owner declarations:
  `moduleRestrictionToOpenDerived`,
  `moduleExtensionByZeroFromOpenDerived`,
  `Functor.IsLeftAdjoint`,
  `derivedCompIso`,
  `Triangle.mk`,
  `distTriang`;
- best owner abstraction:
  `source-facing`: the lower-shriek Mayer-Vietoris distinguished triangle for a two-open cover;
  `core/canonical`: `DerivedCategory (RingedSpace.Modules X)`,
    `moduleRestrictionToOpenDerived`, `moduleExtensionByZeroFromOpenDerived`,
    `Functor.IsLeftAdjoint`, `derivedCompIso`,
    `Triangle.mk`, and `distTriang`;
  `bridge/view`: the theorem-local notation `DLowerShriek[U]` for the canonical composite
    `moduleRestrictionToOpenDerived X U ⋙ moduleExtensionByZeroFromOpenDerived X U`.

Primitive-vs-derived split:
- primitive data: the opens `U, V`, the cover equation `U ⊔ V = ⊤`, and the object `E`;
- derived API: theorem-level existence statements asserting that the corresponding lower-shriek edge
  morphisms occur with the expected restriction and counit formulas written directly in the theorem
  statements, rather than through a separate public predicate layer. -/

-- Proof sketch: represent `E` by a complex of `𝒪_X`-modules, apply restriction and extension by
-- zero termwise, use the classical short exact Mayer-Vietoris sequence of complexes for the cover
-- `X = U ∪ V`, and pass to the associated distinguished triangle in the derived category.

end

end AlgebraicGeometry.RingedSpace
