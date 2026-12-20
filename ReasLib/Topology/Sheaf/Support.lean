/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.Topology.Sheaves.Ring.Definition

/-!
# Supports of additive and ring sheaves

This module owns the support constructions that use only a topological space and a sheaf of
additive groups or rings. Module-sheaf and ringed-space specializations live in their respective
algebraic support modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe u

section AbelianSheaf

variable {X : TopCat.{u}} {U : Opens X}

/-- The support of a local section of an abelian sheaf: points where the germ is nonzero. -/
@[stacks 01AU "local-section support, additive core"]
def abelianSheafSectionSupport (ℱ : X.Sheaf AddCommGrpCat.{u}) (s : ℱ.presheaf.obj (op U)) :
    Set U :=
  { x | ℱ.presheaf.germ U x.1 x.2 s ≠ 0 }

/-- The ambient support of a global section of an abelian sheaf: the points where its germ is
nonzero. -/
@[stacks 01AT "additive global-section support"]
def abelianSheafGlobalSectionSupport
    (ℱ : X.Sheaf AddCommGrpCat.{u}) (s : ℱ.presheaf.obj (op (⊤ : Opens X))) : Set X :=
  {x | ℱ.presheaf.Γgerm x s ≠ 0}

/-- The support of an abelian sheaf: points where the stalk is nonzero. -/
@[stacks 01AT "additive core"]
def abelianSheafSupport (ℱ : X.Sheaf AddCommGrpCat.{u}) : Set X :=
  { x | ¬ IsZero (ℱ.presheaf.stalk x) }

end AbelianSheaf

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

/-- Support of a local section of a sheaf of rings, computed in the underlying additive sheaf. -/
@[stacks 01AU "(2), ring-sheaf section support"]
abbrev ringSectionSupport {U : Opens X} {ℱ : X.Sheaf RingCat.{u}}
    (s : ℱ.presheaf.obj (op U)) : Set U :=
  abelianSheafSectionSupport
    ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ RingCat AddCommGrpCat)).obj ℱ) s

/-- Support of a sheaf of rings: the support of its underlying additive sheaf. -/
abbrev ringSheafSupport (ℱ : X.Sheaf RingCat.{u}) : Set X :=
  abelianSheafSupport
    ((sheafCompose (Opens.grothendieckTopology X) (forget₂ RingCat AddCommGrpCat)).obj ℱ)

end TopCat.Sheaf
