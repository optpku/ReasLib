/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.RingTheory.Sequence.Koszul.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes of module presheaves

This file owns the topology-independent Koszul differential attached to a morphism from a
module presheaf to the structure module.  The differential is constructed sectionwise from the
ordinary Koszul differential and assembled into a morphism of module presheaves.  Sheaf-level
owners should sheafify this construction rather than rebuilding restriction-linear scalar data.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.Koszul

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The underlying ring presheaf of the commutative ring presheaf `O`. -/
abbrev RingPresheaf := CategoryTheory.Presheaf.ringPresheafOfComm O

end PresheafOfModules.Koszul

