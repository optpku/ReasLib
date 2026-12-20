/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Counterexamples.TwoClosedPoints.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Sheaves.Skyscraper

/-!
# The two-closed-points sheaf system

This module packages the filtered system of tail sheaves on
`TopCat.Counterexample.TwoClosedPoints.space`.  The system is parameterized by its value object in
`AddCommGrpCat`; the integer-valued construction in the Stacks Project is a specialization.

The section objects are categorical products and all reindexing maps use `Pi.map'`, so the API
does not duplicate the additive-function implementation already provided by `AddCommGrpCat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat.Sheaf

noncomputable section

universe u

namespace TopCat.Counterexample.TwoClosedPoints

/-- The stalk functor at a point of the two-closed-points space. -/
abbrev stalkFunctor {C : Type u} [Category.{0} C] [HasColimits C]
    (x : space) : space.Sheaf C ⥤ C :=
  TopCat.Sheaf.forget C space ⋙ TopCat.Presheaf.stalkFunctor C x

/-- The global-sections functor on the two-closed-points space. -/
abbrev globalSections {C : Type u} [Category.{0} C] : space.Sheaf C ⥤ C :=
  (sheafSections (Opens.grothendieckTopology space) C).obj (op ⊤)

namespace Tail

variable (A : AddCommGrpCat)

include A

/-- The generic indices in the tail beginning at `n` which lie in an ambient open `U`. -/
abbrev index (n : ℕ) (U : Opens space) : Type :=
  {m : ℕ // n ≤ m ∧ Point.generic m ∈ U}

/-- The map of tail indices induced by restricting an ambient open. -/
def indexMap (n : ℕ) {U V : Opens space} (i : U ≤ V) :
    index n U → index n V :=
  fun x ↦ ⟨x.1, x.2.1, i x.2.2⟩

/-- The `A`-valued sections of the tail beginning at `n` over an ambient open `U`. -/
abbrev sections (n : ℕ) (U : Opens space) : AddCommGrpCat :=
  ∏ᶜ fun _ : index n U ↦ A

/-- Restriction of tail sections along an inclusion of ambient opens. -/
def restrict (n : ℕ) {U V : Opens space} (i : U ≤ V) :
    sections A n V ⟶ sections A n U :=
  Pi.map' (indexMap n i) (fun _ ↦ 𝟙 A)

/-- The constant `A`-sheaf on the tail subspace. -/
abbrev constantSheaf (n : ℕ) : (tailSpace n).Sheaf AddCommGrpCat :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology (tailSpace n)) AddCommGrpCat).obj A

/-- The canonical pushforward of the constant `A`-sheaf from the tail subspace. -/
abbrev canonicalSheaf (n : ℕ) : space.Sheaf AddCommGrpCat :=
  (pushforward AddCommGrpCat (tailInclusion n)).obj (constantSheaf A n)

/-- The map of tail indices induced by discarding the first part of a tail. -/
def stageIndexMap {i j : ℕ} (h : i ≤ j) (U : Opens space) :
    index j U → index i U :=
  fun x ↦ ⟨x.1, le_trans h x.2.1, x.2.2⟩

/-- The stage transition on sections obtained by discarding the initial part of a tail. -/
def sectionMap {i j : ℕ} (h : i ≤ j) (U : Opens space) :
    sections A i U ⟶ sections A j U :=
  Pi.map' (stageIndexMap h U) (fun _ ↦ 𝟙 A)

/-- The product of copies of `A` indexed by the tail beginning at `n`. -/
abbrev product (n : ℕ) : AddCommGrpCat :=
  ∏ᶜ fun _ : {m : ℕ // n ≤ m} ↦ A

/-- The reindexing map between tail products induced by an inequality of stages. -/
def productMap {i j : ℕ} (h : i ≤ j) : product A i ⟶ product A j :=
  Pi.map' (fun x : {m : ℕ // j ≤ m} ↦ ⟨x.1, le_trans h x.2⟩) (fun _ ↦ 𝟙 A)

end Tail

end TopCat.Counterexample.TwoClosedPoints

end
