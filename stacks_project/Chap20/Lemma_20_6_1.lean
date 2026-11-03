/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.Topology.Opens.Point
public import ReasLib.CategoryTheory.Sites.Point.Enough
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Picard
public import ReasLib.AlgebraicGeometry.RingedSpace.LocallyRinged
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged.Point
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.Cohomology

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open SheafOfModules.RingedSite
open scoped RingedSpacePicard

noncomputable section

namespace AlgebraicGeometry.RingedSpace

/-
Domain-style sampling for Lemma 20.6.1:
- primary domain: units sheaves and Picard groups of ringed spaces, with the source statement
  comparing `H¹(X, 𝒪_Xˣ)` to the Picard group of `X`;
- sampled owner declarations:
  `Pic(X)`,
  `Sheaf.IsLocallyRinged`,
  `SheafOfModules.RingedSite.PicardGroup`,
  `CategoryTheory.Sheaf.unitsAddSheaf`,
  `ringedSiteUnitsSheaf_H1_equiv_picardGroup`,
  `RingedSpace.StalkLocalRing.localUnitDichotomy`,
  `Sheaf.nontrivialityMap_isIso_iff_stalk_nontrivial`;
- best owner abstraction: the canonical owner theorem is the ringed-site comparison
  `ringedSiteUnitsSheaf_H1_equiv_picardGroup`, and the Chapter 20 item should be only its
  ringed-space specialization between `CategoryTheory.Sheaf.unitsAddSheaf X.sheaf` and `Pic(X)`,
  with the Chapter 17 stalk-local-ring bridge feeding the Chapter 18 owner
  `Sheaf.IsLocallyRinged`, rather than keeping the local-unit and equalizer clauses as parallel ad
  hoc data in the main declaration;
- primitive data: the ringed space `X` and the source-facing stalkwise local-ring hypothesis;
- derived API: the degree-`1` cohomology group of the units sheaf and the ringed-space Picard
  group `Pic(X)`, compared by a theorem-level bijective additive map.

Source/core/bridge triage:
- `source-facing`: the ringed-space comparison `H¹(X, 𝒪_Xˣ) ≃ Pic(X)` under
  stalkwise local-ring hypotheses;
- `core/canonical`: `ringedSiteUnitsSheaf_H1_equiv_picardGroup`,
  `CategoryTheory.Sheaf.unitsAddSheaf`, `SheafOfModules.RingedSite.PicardGroup`,
  `Sheaf.IsLocallyRinged`,
  `RingedSpace.StalkLocalRing.localUnitDichotomy`, and
  `Sheaf.nontrivialityMap_isIso_iff_stalk_nontrivial`;
- `bridge/view`: specialization of the ringed-site owners to the structure sheaf `X.sheaf`.
-/

end AlgebraicGeometry.RingedSpace
