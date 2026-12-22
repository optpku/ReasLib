/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import ReasLib.CategoryTheory.InverseSystem.EventualZero
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.InverseSystem.ShortExact
public import ReasLib.CategoryTheory.InverseSystem.TailDecomposition
public import ReasLib.CategoryTheory.Subobject.Image
public import ReasLib.CategoryTheory.Linear.PrincipalPower
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Concrete principal-power towers of modules

This file gives concrete `ModuleCat` models for the categorical principal-power kernel and
quotient systems.  The stages are torsion submodules and module quotients, so downstream module
arguments can use elements without reopening the abstract kernel and cokernel constructions.

-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem

universe u

namespace CategoryTheory.ModuleCat.PrincipalPower

variable {A : Type u} [CommRing A]

/-- The concrete submodule `f ^ n • M`. -/
@[stacks 0H33 "concrete principal-power submodule"]
abbrev submodule (f : A) (M : ModuleCat.{u} A) (n : ℕ) : Submodule A M :=
  principalPowerIdeal f n • (⊤ : Submodule A M)

/-- The concrete quotient stage `M ⧸ f ^ (n + 1) • M`. -/
@[stacks 0H33 "concrete principal-power quotient stage"]
abbrev quotientStage (f : A) (M : ModuleCat.{u} A) (n : ℕ) : ModuleCat.{u} A :=
  ModuleCat.of A (M ⧸ submodule f M (n + 1))

/-- The concrete submodule of elements annihilated by `f ^ n`. -/
@[stacks 0H33 "concrete principal-power torsion submodule"]
abbrev torsionSubmodule (f : A) (M : ModuleCat.{u} A) (n : ℕ) : Submodule A M :=
  Submodule.torsionBy A M (f ^ n)

/-- The concrete stage `M[f ^ (n + 1)]` of principal-power torsion. -/
@[stacks 0H33 "concrete principal-power torsion stage"]
abbrev torsionStage (f : A) (M : ModuleCat.{u} A) (n : ℕ) : ModuleCat.{u} A :=
  ModuleCat.of A (torsionSubmodule f M (n + 1))

end CategoryTheory.ModuleCat.PrincipalPower
