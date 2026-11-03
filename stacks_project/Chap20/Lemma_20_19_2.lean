/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import ReasLib.Topology.Sheaf.HigherDirectImage

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace TopCat
open TopCat.Sheaf

noncomputable section

universe u

namespace CategoryTheory
namespace Sheaf

/-
Domain-style sampling for Lemma 20.19.2:
- primary domain: filtered colimits, cohomology presheaves, and higher direct images of abelian
  sheaves on topological spaces;
- sampled declarations in this domain:
  `CategoryTheory.Limits.colimit.post`,
  `CategoryTheory.Limits.colimit.ι_post`,
  `CategoryTheory.Sheaf.cohomologyPresheafFunctor`,
  `TopCat.Sheaf.higherDirectImageFunctor`,
  `TopCat.Sheaf.pushforward`;
- best owner abstraction: the comparison morphism from the colimit of the objectwise cohomology
  of the higher direct images to the higher direct image of the colimit sheaf is already the
  canonical `colimit.post` for `TopCat.Sheaf.higherDirectImageFunctor f p`, while the basis
  hypothesis is expressed
  by the canonical `colimit.post` for `cohomologyPresheafFunctor`;
- primitive-vs-derived split:
  the primitive data are the filtered diagram `ℱ` and the owner functor
  `TopCat.Sheaf.higherDirectImageFunctor f p`,
  together with the objectwise cohomology owner
  `cohomologyPresheafFunctor (Opens.grothendieckTopology X) p`;
  a bare `IsIsomorphic` between the source and target sheaves was only derived API, weaker than
  the canonical comparison-map statement already available from `colimit.post`;
- source/core/bridge triage:
  `source-facing`: the higher-direct-image colimit comparison theorem below and its explicit-basis
  companion API;
  `core/canonical`: `colimit.post`, `TopCat.Sheaf.higherDirectImageFunctor`, and
  `cohomologyPresheafFunctor`;
  `bridge/view`: the basis hypothesis expressed on opens of the target space through the preimage
  opens `Opens.comap f.hom V`.
-/

variable {X Y : TopCat.{u}} {I : Type u} [Category.{u} I] [IsFiltered I]
variable (f : X ⟶ Y)
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (X.Sheaf AddCommGrpCat.{u})]
variable [HasColimitsOfShape I (X.Sheaf AddCommGrpCat.{u})]
variable [HasColimitsOfShape I (Y.Sheaf AddCommGrpCat.{u})]

/- The basiswise comparison is source-facing theorem API rather than an `IsIso` instance: until the
comparison is proved without proof debt, exposing it as instance data would introduce a public
sorry-backed inverse witness. -/

-- Proof sketch: identify `R^p f_*` with the sheafification of the presheaf
-- `V ↦ H^p(f⁻¹(V), -)` via Lemma `20.7.3`, use that sheafification preserves colimits, and apply
-- the basis hypothesis to show that the colimit cohomology presheaf and the cohomology presheaf
-- of the colimit sheaf induce an isomorphism on the canonical higher-direct-image comparison map.
/- The source-facing theorem wrapper likewise drops the unused section variables so its public
surface matches the actual mathematical inputs. -/

end Sheaf
end CategoryTheory
