/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import ReasLib.Topology.OpenCover.Refinement
public import ReasLib.Topology.Presheaf.Cech.TermIso
public import ReasLib.Topology.Sheaf.Cohomology.Cech.ColimitComparison

/-!
# Čech connecting map in degree zero

A short exact sequence of abelian sheaves on a topological space induces an explicit boundary
map from global sections of the quotient to global Čech cohomology in degree one of the kernel.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.Cech

variable {X : TopCat.{u}}

/-- A choice of open cover together with local `F₂`-lifts of a global section of `F₃`. -/
structure Lift {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (τ : S.X₃.presheaf.obj (op ⊤)) where
  /-- The open cover on which local lifts exist. -/
  cover : OpenCover.{u} X
  /-- The local `F₂`-section over each member of the cover. -/
  localSection : ∀ i : cover.index, S.X₂.presheaf.obj (op (cover.obj i))
  /-- Each local section maps to the restriction of the global `F₃`-section. -/
  isLift : ∀ i : cover.index,
    S.g.hom.app (op (cover.obj i)) (localSection i) =
      S.X₃.presheaf.map (homOfLE (le_top : cover.obj i ≤ ⊤)).op τ

/-- Package an indexed family of local `F₂`-lifts on a given open cover. -/
def Lift.ofFamily {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (𝒰 : OpenCover.{u} X)
    (s : ∀ i : 𝒰.index, S.X₂.presheaf.obj (op (𝒰.obj i)))
    (hs : ∀ i : 𝒰.index,
      S.g.hom.app (op (𝒰.obj i)) (s i) =
        S.X₃.presheaf.map (homOfLE (le_top : 𝒰.obj i ≤ ⊤)).op τ) :
    Lift τ where
  cover := 𝒰
  localSection := s
  isLift := hs

/-- Opens on which a local `F₂`-lift of a global `F₃`-section exists. -/
def Lift.Index {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (τ : S.X₃.presheaf.obj (op ⊤)) : Type u :=
  { V : Opens X // ∃ t : S.X₂.presheaf.obj (op V),
      S.g.hom.app (op V) t =
        S.X₃.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op τ }

/-- The `F₂`-valued Čech 1-cochain given by differences of restricted local lifts. -/
def coboundary {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    TopCat.Presheaf.Cech.term L.cover.obj S.X₂.presheaf 1 :=
  fun σ ↦
    S.X₂.presheaf.map
        (homOfLE (iInf_le (fun a ↦ L.cover.obj (σ a)) 0)).op (L.localSection (σ 0)) -
      S.X₂.presheaf.map
        (homOfLE (iInf_le (fun a ↦ L.cover.obj (σ a)) 1)).op (L.localSection (σ 1))

/-- A total inverse-based `F₁`-valued cochain associated to the difference cochain. Under
short exactness it is the unique cochain mapped by `S.f` to that difference. -/
def cochain {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    TopCat.Presheaf.Cech.term L.cover.obj S.X₁.presheaf 1 :=
  fun σ ↦ Function.invFun (fun t ↦ S.f.hom.app
      (op (TopCat.Presheaf.Cech.intersection L.cover.obj σ)) t)
    (coboundary L σ)

end TopCat.Sheaf.Cohomology.Cech

end
