/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Presheaf.Cech.Coordinates
public import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coordinate comparison for ordinary Čech complexes

The ordinary Čech degree objects are compared with tuple-indexed section groups, and their
differentials are identified with the alternating coordinate formula.
-/

@[expose] public section

open CategoryTheory Opposite TopCat.Presheaf TopologicalSpace
open CategoryTheory.Limits
open scoped BigOperators

noncomputable section

universe u v

namespace TopCat.Presheaf.Cech

variable {X : TopCat.{u}} {ι : Type v}

/- The ordinary Cech owner and the coordinate product use definitionally different presentations.
   This file records the concrete comparison once, so later ordered/alternating constructions do
   not need to rebuild the product data. -/

/-- Evaluation at one tuple is the canonical projection from the coordinate term. -/
def termEval (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) (σ : Fin (p + 1) → ι) :
    term 𝒰 F p ⟶ F.obj (op (intersection 𝒰 σ)) :=
  AddCommGrpCat.ofHom (Pi.evalAddMonoidHom
    (fun τ : Fin (p + 1) → ι ↦ F.obj (op (intersection 𝒰 τ))) σ)

/-- The coordinatewise projection map into the function presentation. -/
def termProductHom (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    (∏ᶜ fun σ : Fin (p + 1) → ι ↦ F.obj (op (intersection 𝒰 σ))) ⟶ term 𝒰 F p :=
  AddCommGrpCat.ofHom (AddMonoidHom.pi
    (fun σ : Fin (p + 1) → ι ↦
      AddCommGrpCat.Hom.hom (Pi.π
        (fun τ : Fin (p + 1) → ι ↦ F.obj (op (intersection 𝒰 τ))) σ)))

/-- The map assembling a tuple-indexed family of sections into a product. -/
def termProductInv (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    term 𝒰 F p ⟶ (∏ᶜ fun σ : Fin (p + 1) → ι ↦ F.obj (op (intersection 𝒰 σ))) :=
  Pi.lift (fun σ : Fin (p + 1) → ι ↦ termEval 𝒰 F p σ)

end TopCat.Presheaf.Cech

end
