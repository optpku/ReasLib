/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Čech fibre products of fppf covering families

The iterated fibre products
`V_{σ 0} ×_U ⋯ ×_U V_{σ n}` of an indexed family of morphisms of algebraic
spaces are re-bundled as objects of `Over X`. Čech descent is expressed as a
predicate on `ObjectProperty (Over X)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Fppf

/-- Recursive Čech fibre together with its structure morphism to the base. -/
def fibreWithToBase {S : Scheme.{u}} {U : AlgebraicSpace S} {ι : Type v}
    (V : ι → AlgebraicSpace S) (f : ∀ i, V i ⟶ U) (n : ℕ)
    (σ : Fin (n + 1) → ι) : (W : AlgebraicSpace S) × (W ⟶ U) :=
  match n with
  | 0 => ⟨V (σ 0), f (σ 0)⟩
  | n + 1 =>
    let tailHom := (fibreWithToBase V f n (fun k ↦ σ k.succ)).2
    ⟨pullback (f (σ 0)) tailHom, pullback.snd (f (σ 0)) tailHom ≫ tailHom⟩

/-- The Čech fibre product `V_{σ 0} ×_U ⋯ ×_U V_{σ n}`. -/
def fibre {S : Scheme.{u}} {U : AlgebraicSpace S} {ι : Type v}
    (V : ι → AlgebraicSpace S) (f : ∀ i, V i ⟶ U) (n : ℕ)
    (σ : Fin (n + 1) → ι) : AlgebraicSpace S :=
  (fibreWithToBase V f n σ).1

/-- The structure morphism `V_{σ 0} ×_U ⋯ ×_U V_{σ n} ⟶ U`. -/
def fibreToBase {S : Scheme.{u}} {U : AlgebraicSpace S} {ι : Type v}
    (V : ι → AlgebraicSpace S) (f : ∀ i, V i ⟶ U) (n : ℕ)
    (σ : Fin (n + 1) → ι) : fibre V f n σ ⟶ U :=
  (fibreWithToBase V f n σ).2

/-- The Čech fibre product of a family in `Over X`, as an object of `Over X`. -/
def fibreOver {S : Scheme.{u}} {X : AlgebraicSpace S} {W : Over X} {ι : Type v}
    (V : ι → Over X) (h : ∀ i, V i ⟶ W) (n : ℕ) (σ : Fin (n + 1) → ι) :
    Over X :=
  Over.mk (fibreToBase (fun i ↦ (V i).left) (fun i ↦ (h i).left) n σ ≫ W.hom)

end AlgebraicGeometry.AlgebraicSpace.Fppf
