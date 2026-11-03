/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap20.Lemma_20_23_3

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory TopologicalSpace

noncomputable section

universe u v

variable {X : TopCat.{u}} {ι : Type v}

/- Domain-style sampling for Remark 20.23.5:
- primary domain: ordered and alternating Čech cochain complexes for a family of opens indexed by
  a type endowed with a chosen total order.
- sampled owner declarations:
  `orderedCechComplexOfOrder`,
  `alternatingCechComplex`,
  `orderedCechComparison`,
  `orderedCechComparisonOfOrderIso`.
- best owner abstraction: `orderedCechComplexOfOrder o 𝒰 F` from `Definition_20_23_2`, together
  with the canonical `IsIso (orderedCechComparison 𝒰 F)` instance from `Lemma_20_23_3`, viewed
  through the explicit-order bridge `orderedCechComparisonOfOrderIso`; this remark should remain
  at the `bridge/view` layer by comparing two order choices through the common alternating owner.

Source/core/bridge triage:
- `source-facing`: Remark 20.23.5, asserting that changing the total order on the index set does
  not change the ordered Čech complex up to canonical isomorphism.
- `core/canonical`: `orderedCechComplexOfOrder o 𝒰 F` and `alternatingCechComplex 𝒰 F`.
- `bridge/view`: the order-change isomorphism obtained by composing the canonical isomorphisms from
  each ordered complex to the alternating complex.

Primitive data versus derived API:
- primitive data: the two linear orders `o₁`, `o₂`, the cover `𝒰`, and the presheaf `F`.
- derived API: the comparison isomorphism between the two ordered Čech complexes. -/

