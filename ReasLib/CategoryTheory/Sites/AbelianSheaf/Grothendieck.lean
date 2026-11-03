/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Grothendieck structure on abelian sheaves

This leaf owns the reusable instance chain from the Grothendieck structure on abelian sheaves to
functorial injective embeddings and enough injectives. Consumers do not need to install a local
small model of the site.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.AbelianSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

end CategoryTheory.AbelianSheaf
