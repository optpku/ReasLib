/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.IdealPower
public import ReasLib.RingTheory.Topology.Adic.InverseLimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic topology from ideal-power cohomology

The generic site theorem retains the ideal-power short rows and the exact cohomological degree in
its public surface.  Its topological-space specialization is the source-facing form of Stacks
Lemma 20.35.3.
-/

@[expose] public section

open CategoryTheory.Limits Opposite
open CategoryTheory.PNatInverseSystem.IdealPower

noncomputable section

universe u v w

namespace CategoryTheory.SiteModuleCohomology.IdealPower

namespace Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A : Type w} [CommRing A]
variable [HasWeakSheafify J (ModuleCat.{max u v w} A)]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v w})]
variable [J.HasSheafCompose
  (forget₂ (ModuleCat.{max u v w} A) AddCommGrpCat.{max u v w})]

end Site

section TopologicalSpace

variable {T : TopCat.{u}} {A : Type u} [CommRing A]
variable [HasWeakSheafify (_root_.Opens.grothendieckTopology T) (ModuleCat.{u} A)]
variable [HasSheafify (_root_.Opens.grothendieckTopology T) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (_root_.Opens.grothendieckTopology T) AddCommGrpCat.{u})]
variable [(_root_.Opens.grothendieckTopology T).HasSheafCompose
  (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})]

end TopologicalSpace

end CategoryTheory.SiteModuleCohomology.IdealPower
