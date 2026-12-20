/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.Scheme.AdicThickening

/-!
# Grothendieck's algebraization theorem

A cartesian successor ladder of schemes over the adic spectra of a complete
Noetherian ring, equipped with compatible invertible sheaves whose first stage
is proper with an ample invertible sheaf, algebraizes to a proper morphism
with an ample invertible sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Compatibility of restriction isomorphisms `ψ n : (Modules.pullback (e n)).obj M ≅ L n`
with the given transition isomorphisms `φ n` along a cone `e n = succ n ≫ e (n + 1)`. -/
def sheafIsoCompatible {X : ℕ+ → Scheme.{u}} {W : Scheme.{u}}
    (succ : ∀ n, X n ⟶ X (n + 1)) (L : ∀ n, (X n).Modules)
    (φ : ∀ n, (Modules.pullback (succ n)).obj (L (n + 1)) ≅ L n)
    (M : W.Modules) (e : ∀ n, X n ⟶ W)
    (he : ∀ n, e n = succ n ≫ e (n + 1))
    (ψ : ∀ n, (Modules.pullback (e n)).obj M ≅ L n) : Prop :=
  ∀ n, (Modules.pullback (succ n)).mapIso (ψ (n + 1)) ≪≫ φ n =
    (Modules.pullbackComp (succ n) (e (n + 1))).app M ≪≫
      (Modules.pullbackCongr (he n).symm).app M ≪≫ ψ n

/-- `sheafIsoCompatible` is the iso-level naturality equation for restriction along the cone. -/
theorem sheafIsoCompatible_iff {X : ℕ+ → Scheme.{u}} {W : Scheme.{u}}
    (succ : ∀ n, X n ⟶ X (n + 1)) (L : ∀ n, (X n).Modules)
    (φ : ∀ n, (Modules.pullback (succ n)).obj (L (n + 1)) ≅ L n)
    (M : W.Modules) (e : ∀ n, X n ⟶ W)
    (he : ∀ n, e n = succ n ≫ e (n + 1))
    (ψ : ∀ n, (Modules.pullback (e n)).obj M ≅ L n) :
    sheafIsoCompatible succ L φ M e he ψ ↔
      ∀ n, (Modules.pullback (succ n)).mapIso (ψ (n + 1)) ≪≫ φ n =
        (Modules.pullbackComp (succ n) (e (n + 1))).app M ≪≫
          (Modules.pullbackCongr (he n).symm).app M ≪≫ ψ n :=
  Iff.rfl

end AlgebraicGeometry.Scheme
