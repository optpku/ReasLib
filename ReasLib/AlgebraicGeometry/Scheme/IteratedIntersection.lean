/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Proper.Over
public import ReasLib.AlgebraicGeometry.Scheme.Over.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Square

/-!
# Ordered intersections of schemes over a base

A nonempty ordered family of schemes over a base `S` mapping to a common target
has an iterated fibre product in the category of schemes over `S`. The recursion
starts with the first member and forms a pullback over the target each time a new
member is added. The construction supplies the map to the common target and
projections to the first and last members.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IteratedIntersection

/-- Recursion producing an intersection together with its target map. -/
def cone {S : Scheme.{u}} {X : Over S} :
    (n : ℕ) → (Y : Fin (n + 1) → Over S) → (∀ j, Y j ⟶ X) → Over X
  | 0, Y, f => Over.mk (f 0)
  | n + 1, Y, f =>
      let previous := cone n (fun j ↦ Y j.castSucc) (fun j ↦ f j.castSucc)
      Over.mk (pullback.snd (f (Fin.last (n + 1))) previous.hom ≫ previous.hom)

/-- The recursively chosen ordered intersection of a nonempty family of
over-objects mapping to a common target. -/
def object {S : Scheme.{u}} {X : Over S} {n : ℕ}
    (Y : Fin (n + 1) → Over S) (f : ∀ j, Y j ⟶ X) : Over S :=
  (cone n Y f).left

/-- The canonical map from an ordered intersection to its common target. -/
def toTarget {S : Scheme.{u}} {X : Over S} {n : ℕ}
    (Y : Fin (n + 1) → Over S) (f : ∀ j, Y j ⟶ X) : object Y f ⟶ X :=
  (cone n Y f).hom

/-- The projection from an ordered intersection to its first member. -/
def toInit {S : Scheme.{u}} {X : Over S} {n : ℕ}
    (Y : Fin (n + 1) → Over S) (f : ∀ j, Y j ⟶ X) : object Y f ⟶ Y 0 :=
  match n, Y, f with
  | 0, _, _ => 𝟙 _
  | n + 1, Y, f =>
      pullback.snd (f (Fin.last (n + 1)))
          (toTarget (fun j ↦ Y j.castSucc) (fun j ↦ f j.castSucc)) ≫
        toInit (fun j ↦ Y j.castSucc) (fun j ↦ f j.castSucc)

/-- The projection from an ordered intersection to its last member. -/
def toLast {S : Scheme.{u}} {X : Over S} {n : ℕ}
    (Y : Fin (n + 1) → Over S) (f : ∀ j, Y j ⟶ X) :
    object Y f ⟶ Y (Fin.last n) :=
  match n, Y, f with
  | 0, _, _ => 𝟙 _
  | n + 1, Y, f =>
      pullback.fst (f (Fin.last (n + 1)))
        (toTarget (fun j ↦ Y j.castSucc) (fun j ↦ f j.castSucc))

end AlgebraicGeometry.Scheme.IteratedIntersection
