/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.RingTheory.Normal.Ring
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Dualizing modules

For a commutative Noetherian ring `A`, `ModuleCat.IsDualizingModule` requires
an `A`-module to be finitely generated and every integer shift of its
degree-zero complex to be an intrinsic dualizing complex in the derived
category of `A`-modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ModuleCat

/-- A finite module over a Noetherian ring is dualizing when every shift of
its degree-zero derived complex is an intrinsic dualizing complex. -/
def IsDualizingModule {A : Type u} [CommRing A] [IsNoetherianRing A]
    (ω : ModuleCat.{u} A) : Prop :=
  Module.Finite A ω ∧
    ∀ n : ℤ, DerivedCategory.IsDualizing ((ModuleCat.single0 ω)⟦n⟧)

namespace IsDualizingModule

end IsDualizingModule
end ModuleCat
