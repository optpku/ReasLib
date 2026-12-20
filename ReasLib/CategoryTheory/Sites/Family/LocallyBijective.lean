/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.EnoughObjects
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coverwise local bijectivity of presheaf maps

This module records the concrete presentation in which every object has a
covering family on whose members a map of set-valued presheaves is bijective.
It is a convenient sufficient criterion for Mathlib's sieve-based local
injectivity, local surjectivity, and `GrothendieckTopology.W` predicates.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.GrothendieckTopology

universe v u

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable {F G : Cᵒᵖ ⥤ Type (max u v)} (η : F ⟶ G)

/-- `η` is componentwise bijective on a covering family over every object of `C`. -/
def HasCoverByBijective : Prop :=
  ∀ U : C, ∃ families : Limits.FormalCoproduct.{max u v} (CategoryTheory.Over U),
    Sieve.ofArrows (fun i => (families.obj i).left) (fun i => (families.obj i).hom) ∈ J U ∧
      ∀ i : families.index, Function.Bijective (η.app (op (families.obj i).left))

namespace HasCoverByBijective

variable {J η}

end HasCoverByBijective

end CategoryTheory.Presheaf
