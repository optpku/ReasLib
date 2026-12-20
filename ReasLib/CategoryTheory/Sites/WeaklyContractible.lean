/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Cover
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weakly contractible objects of a site

This module owns the section-surjectivity formulation of weak contractibility and its canonical
cover-map characterization.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- An object is weakly contractible when every locally surjective morphism of sheaves of sets is
surjective on its sections over that object. -/
@[stacks 090L "(1)"]
class IsWeaklyContractible (U : C) : Prop where
  /-- Every locally surjective sheaf map is surjective on sections over `U`. -/
  surjective_sections {F G : Sheaf J (Type (max u v))}
      (pi : F ⟶ G) (_ : Sheaf.IsLocallySurjective pi) :
      Function.Surjective (pi.hom.app (op U))

section

variable [HasWeakSheafify J (Type (max u v))]

namespace IsWeaklyContractible

end IsWeaklyContractible

end

end CategoryTheory.GrothendieckTopology
