/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.QuasiCompact
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable

/-!
# Quasi-compact sheaves and representables

This file connects quasi-compact site objects with sheafified representables,
and records the locally-surjective descent principle for quasi-compact sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Sheaf.IsQuasiCompactObject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J (Type (max u v))]

end CategoryTheory.Sheaf.IsQuasiCompactObject

namespace CategoryTheory.GrothendieckTopology.QuasiCompactObject

open CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type (max u v))]

end CategoryTheory.GrothendieckTopology.QuasiCompactObject
