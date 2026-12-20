/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedExtension.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit Derived Extension Models Along a Cone

A cone over a sequential inverse system of commutative rings supplies maps from its vertex ring
to every stage.  A `DerivedExtension.ConeModel` records explicit derived extension models along
those stage maps and along the successor maps of the system.  Canonical comparison isomorphisms
for composite extension then assemble the base changes of one derived module into a varying-ring
derived tower and, after restriction, a fixed-base inverse system under the original module.
@stack 064M
@stack 0CQF
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedExtension

variable {A : SequentialInverseSystem CommRingCat.{u}}

/-- Explicit derived extension models along every leg and every successor map of a cone over a
sequential inverse system of commutative rings. -/
@[stacks 0CQF "explicit derived extension models along a ring inverse-system cone"]
structure ConeModel (s : Cone A) where
  /-- The explicit extension model from the cone vertex to stage `n`. -/
  stage (n : ℕ) : DerivedExtension (s.stageMap n).hom
  /-- The explicit extension model along the successor map from stage `n + 1` to stage `n`. -/
  step (n : ℕ) : DerivedExtension (A.stepMap n).hom

namespace ConeModel

variable {s : Cone A}

/-- The canonical comparison from iterated extension through stage `n + 1` to direct extension
from the cone vertex to stage `n`. -/
@[stacks 064M "iterated-to-direct extension comparison along a cone"]
noncomputable abbrev stepComparison (E : ConeModel s)
    (K : DerivedCategory (ModuleCat.{u, u} (s.pt : Type u))) (n : ℕ) :
    (E.step n).obj ((E.stage (n + 1)).obj K) ⟶ (E.stage n).obj K :=
  (compObjIsoOfEq (s.stageMap n).hom
    (E.stage (n + 1)) (E.step n) (E.stage n)
    (congrArg CommRingCat.Hom.hom
      (s.w ((homOfLE (Nat.le_add_right n 1)).op)).symm) K).hom

/-- The varying-ring derived tower obtained by explicitly extending `K` to every stage of the
cone and using the canonical composition comparisons as base-change maps. -/
@[stacks 0CQF "derived base-change tower along a ring inverse-system cone"]
noncomputable def tower (E : ConeModel s)
    (K : DerivedCategory (ModuleCat.{u, u} (s.pt : Type u))) : DerivedTower A :=
  DerivedTower.ofBaseChange E.step
    (fun n ↦ (E.stage n).obj K)
    (fun n ↦ E.stepComparison K n)

/-- The fixed-base inverse system obtained by restricting the explicit derived extension tower
back to the vertex ring of the cone. -/
@[stacks 0CQF "fixed-base derived extension system along a cone"]
noncomputable abbrev system (E : ConeModel s)
    (K : DerivedCategory (ModuleCat.{u, u} (s.pt : Type u))) :
    SequentialInverseSystem (DerivedCategory (ModuleCat.{u, u} (s.pt : Type u))) :=
  (E.tower K).restrict s

/-- The stagewise comparison between the fixed-base systems produced by two explicit cone
models. -/
noncomputable def systemIsoApp (E F : ConeModel s)
    (K : DerivedCategory (ModuleCat.{u, u} (s.pt : Type u))) (n : ℕ) :
    (E.system K).obj (op n) ≅ (F.system K).obj (op n) :=
  (derivedRestrictionOfScalars (s.stageMap n).hom).mapIso
    (((E.stage n).iso (F.stage n)).app K)

/-- The adjunction unit from `K` to stage `n` of the fixed-base derived extension system. -/
@[stacks 0CQF "unit map to a stage of a derived extension system"]
noncomputable def unitAt (E : ConeModel s)
    (K : DerivedCategory (ModuleCat.{u, u} (s.pt : Type u))) (n : ℕ) :
    K ⟶ (E.system K).obj (op n) :=
  (E.stage n).adjunction.unit.app K

end ConeModel

end CategoryTheory.ModuleCat.DerivedExtension
