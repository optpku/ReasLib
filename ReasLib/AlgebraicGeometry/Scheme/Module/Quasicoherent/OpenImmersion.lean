/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward

/-!
# Quasi-coherent modules and open immersions
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A : Type u} [CommRing A]
variable {U X : Scheme.{u}}

/-- Restricting the affine reconstruction morphism for the pushforward of a module along an
open immersion, followed by the restriction-pushforward counit. -/
noncomputable def tildeGlobalSectionsRestrictMap
    (j : U ⟶ Spec (.of A)) [IsOpenImmersion j]
    (ℱ : U.Modules) :
    (tilde ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj ((pushforward j).obj ℱ))).restrict j ⟶
      ℱ :=
  (restrictFunctor j).map
      (fromTildeΓ (R := CommRingCat.of A) (M := (pushforward j).obj ℱ)) ≫
    (restrictAdjunction j).counit.app ℱ

end AlgebraicGeometry.Scheme.Modules
