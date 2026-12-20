/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.CategoryTheory.InverseSystem.Sequential

@[expose] public section

/-!
# Milnor Difference Maps for Sequential Inverse Systems

This leaf owns the product-level difference map `1 - shift` of a sequential
inverse system, the maps induced on such products, and their naturality. It is
independent of derived and triangulated categories; derived-limit constructions
can use this elementary categorical API.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w x

namespace CategoryTheory.SequentialInverseSystem

variable {C : Type u} [Category.{v} C]

section

variable [Preadditive C]

/-- The Milnor difference endomorphism `1 - shift` of the product of a sequential inverse
system. -/
@[stacks 08TC]
def milnorDifferenceMap (K : SequentialInverseSystem C) [HasProduct K.family] :
    ∏ᶜ K.family ⟶ ∏ᶜ K.family :=
  𝟙 _ - Pi.map' Nat.succ (fun n ↦ K.transitionMap (Nat.le_succ n))

end

section SplitEpi

variable [Preadditive C]

end SplitEpi

section MapSplitEpi

variable {D : Type w} [Category.{x} D] [Preadditive C] [Preadditive D]

end MapSplitEpi

/-- The product-level map induced by a morphism of sequential inverse systems. -/
@[stacks 08TC]
noncomputable abbrev productMap {K L : SequentialInverseSystem C}
    [HasProduct K.family] [HasProduct L.family] (φ : K ⟶ L) :
    ∏ᶜ K.family ⟶ ∏ᶜ L.family :=
  Pi.lift fun n ↦ Pi.π K.family n ≫ φ.app (op n)

section

variable [Preadditive C]

end

end CategoryTheory.SequentialInverseSystem
