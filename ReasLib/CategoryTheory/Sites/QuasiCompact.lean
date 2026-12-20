/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range
public import ReasLib.CategoryTheory.Sites.Family
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-compact objects of sites

This module records the chosen-cover and sieve-saturated notions of quasi-compactness for a
site, together with their fixed-target-family formulations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over

universe w u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Presieve

/-- The presieve formed by selecting a subfamily of the arrows already in `R`. -/
abbrev subfamily {U : C} (R : Presieve U) (T : Set R.uncurry) : Presieve U :=
  Presieve.ofArrows (fun i : T ↦ i.1.1.1) (fun i ↦ i.1.1.2)

end Presieve

namespace Precoverage

/-- The precoverage-level predicate underlying quasi-compactness for a chosen-cover site. -/
@[stacks 090H "precoverage owner"]
def QuasiCompactObject (K : Precoverage C) (U : C) : Prop :=
  ∀ (R : Presieve U), R ∈ K U →
    ∃ (S : Presieve U), S ∈ K U ∧
      ∃ (T : Set R.uncurry), T.Finite ∧ S.FactorsThru (R.subfamily T)

end Precoverage

namespace Coverage

/-- An object of a site is quasi-compact when every chosen covering
family admits a covering refinement whose image in the original family is finite. -/
@[stacks 090H]
abbrev QuasiCompactObject (K : Coverage C) (U : C) : Prop :=
  K.toPrecoverage.QuasiCompactObject U

namespace QuasiCompactObject

end QuasiCompactObject

end Coverage

namespace GrothendieckTopology

/-- An object is quasi-compact for a Grothendieck topology when every covering sieve contains a
finite family which is still covering. -/
def QuasiCompactObject (J : GrothendieckTopology C) (U : C) : Prop :=
  ∀ S : J.Cover U,
    ∃ (T : Set S.Arrow) (_ : T.Finite),
      Sieve.ofArrows (fun I : T ↦ I.1.Y) (fun I ↦ I.1.f) ∈ J U

end GrothendieckTopology

end CategoryTheory
