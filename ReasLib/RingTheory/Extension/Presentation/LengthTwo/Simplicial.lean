/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Limit
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.StructureMaps
public import ReasLib.RingTheory.Extension.Presentation.LengthTwo.Terms
public import ReasLib.AlgebraicTopology.SimplicialObject.PolynomialAugmentation

/-!
# Length-two simplicial polynomial diagrams

The construction packages the explicit `P0`, `P1`, `P2` data of a presentation as truncated
simplicial objects in the slice `Over (CommAlgCat.of A B)`, together with the
`2`-coskeleton, matching map, and forgotten augmentation.
-/

public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.SimplicialObject
open CategoryTheory.SimplicialObject.Truncated
open Opposite
open Algebra
open Algebra.Presentation.LengthTwo
open MvPolynomial
open Algebra.PolynomialSite
open SSet.modelCategoryQuillen
open scoped Simplicial SimplexCategory.Truncated

universe u

namespace Algebra.Presentation.LengthTwo

variable {A B ι σ : Type u} [CommRing A] [CommRing B] [Algebra A B]

noncomputable section

/-- The `1`-truncated coefficient algebras `P0` and `P1`. -/
@[expose]
def alg1 (P : Presentation A B ι σ) : Fin 2 → CommAlgCat.{u} A
  | ⟨0, _⟩ => CommAlgCat.of A (term0 P)
  | ⟨1, _⟩ => CommAlgCat.of A (term1 P)
  | ⟨n + 2, h⟩ => nomatch h

/-- The `2`-truncated coefficient algebras `P0`, `P1`, and `P2`. -/
@[expose]
def alg2 (P : Presentation A B ι σ) : Fin 3 → CommAlgCat.{u} A
  | ⟨0, _⟩ => CommAlgCat.of A (term0 P)
  | ⟨1, _⟩ => CommAlgCat.of A (term1 P)
  | ⟨2, _⟩ => CommAlgCat.of A (term2 P)
  | ⟨n + 3, h⟩ => nomatch h

/-- The face `P1 → P0` selected by a coface `δ i : ⦋0⦌ ⟶ ⦋1⦌`. -/
private def faceFromHom (P : Presentation A B ι σ) (φ : ⦋0⦌ ⟶ ⦋1⦌) : term1 P →ₐ[A] P.Ring :=
  if φ = SimplexCategory.δ 0 then faceZero P else faceOne P

/-- Identity, `s0 ∘ d1`, or `s0 ∘ d0` according to a morphism `⦋1⦌ ⟶ ⦋1⦌`. -/
private def term1End (P : Presentation A B ι σ) (φ : ⦋1⦌ ⟶ ⦋1⦌) : term1 P →ₐ[A] term1 P :=
  if φ = 𝟙 _ then AlgHom.id A (term1 P)
  else if φ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 then (degeneracyZero P).comp (faceOne P)
  else (degeneracyZero P).comp (faceZero P)

/-- The algebra map `P2 → P1` induced by a morphism `⦋1⦌ ⟶ ⦋2⦌`, as a composite of
elementary faces and degeneracies. -/
private def faceTwoFromHom (P : Presentation A B ι σ) (φ : ⦋1⦌ ⟶ ⦋2⦌) : term2 P →ₐ[A] term1 P :=
  if φ = SimplexCategory.δ 0 then faceTwo P 0
  else if φ = SimplexCategory.δ 1 then faceTwo P 1
  else if φ = SimplexCategory.δ 2 then faceTwo P 2
  else if φ = SimplexCategory.const ⦋1⦌ ⦋2⦌ 0 then
    (degeneracyZero P).comp ((faceOne P).comp (faceTwo P 2))
  else if φ = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1 then
    (degeneracyZero P).comp ((faceZero P).comp (faceTwo P 2))
  else
    (degeneracyZero P).comp ((faceZero P).comp (faceTwo P 0))

/-- The algebra map `P1 → P2` induced by a morphism `⦋2⦌ ⟶ ⦋1⦌`, as a composite of
elementary faces and degeneracies. -/
private def degeneracyOneFromHom (P : Presentation A B ι σ) (φ : ⦋2⦌ ⟶ ⦋1⦌) :
    term1 P →ₐ[A] term2 P :=
  if φ = SimplexCategory.σ 0 then degeneracyOne P 0
  else if φ = SimplexCategory.σ 1 then degeneracyOne P 1
  else if φ = SimplexCategory.const ⦋2⦌ ⦋1⦌ 0 then (rename Vars.u).comp (faceOne P)
  else (rename Vars.u).comp (faceZero P)

/-- Vertex maps `P2 → P0` selected by a morphism `⦋0⦌ ⟶ ⦋2⦌`. -/
private def vertexFromHom (P : Presentation A B ι σ) (φ : ⦋0⦌ ⟶ ⦋2⦌) : term2 P →ₐ[A] P.Ring :=
  if φ = SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 then (faceOne P).comp (faceTwo P 2)
  else if φ = SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 then (faceZero P).comp (faceTwo P 2)
  else (faceZero P).comp (faceTwo P 0)

/-- The algebra map `P2 → P2` induced by a morphism `⦋2⦌ ⟶ ⦋2⦌`, as a composite of
elementary faces and degeneracies. -/
private def term2End (P : Presentation A B ι σ) (φ : ⦋2⦌ ⟶ ⦋2⦌) : term2 P →ₐ[A] term2 P :=
  if φ = 𝟙 _ then
    AlgHom.id A (term2 P)
  else if φ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 2 then
    (degeneracyOne P 0).comp (faceTwo P 2)
  else if φ = SimplexCategory.σ 1 ≫ SimplexCategory.δ 2 then
    (degeneracyOne P 1).comp (faceTwo P 2)
  else if φ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 then
    (degeneracyOne P 0).comp (faceTwo P 1)
  else if φ = SimplexCategory.σ 1 ≫ SimplexCategory.δ 1 then
    (degeneracyOne P 1).comp (faceTwo P 1)
  else if φ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 then
    (degeneracyOne P 0).comp (faceTwo P 0)
  else if φ = SimplexCategory.σ 1 ≫ SimplexCategory.δ 0 then
    (degeneracyOne P 1).comp (faceTwo P 0)
  else if φ = SimplexCategory.const ⦋2⦌ ⦋2⦌ 0 then
    (rename Vars.u).comp ((faceOne P).comp (faceTwo P 2))
  else if φ = SimplexCategory.const ⦋2⦌ ⦋2⦌ 1 then
    (rename Vars.u).comp ((faceZero P).comp (faceTwo P 2))
  else
    (rename Vars.u).comp ((faceZero P).comp (faceTwo P 0))

/-- Algebra maps of the `1`-truncated object, classified by source and target degree. -/
def hom1 (P : Presentation A B ι σ) :
    ∀ i j : Fin 2, (⦋j.val⦌ ⟶ ⦋i.val⦌) → (alg1 P i ⟶ alg1 P j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 _
  | ⟨0, _⟩, ⟨1, _⟩, _ => CommAlgCat.ofHom (degeneracyZero P)
  | ⟨1, _⟩, ⟨0, _⟩, φ => CommAlgCat.ofHom (faceFromHom P φ)
  | ⟨1, _⟩, ⟨1, _⟩, φ => CommAlgCat.ofHom (term1End P φ)
  | ⟨n + 2, h⟩, _, _ => nomatch h
  | _, ⟨n + 2, h⟩, _ => nomatch h

/-- Algebra maps of the `2`-truncated object, classified by source and target degree. -/
def hom2 (P : Presentation A B ι σ) :
    ∀ i j : Fin 3, (⦋j.val⦌ ⟶ ⦋i.val⦌) → (alg2 P i ⟶ alg2 P j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 _
  | ⟨0, _⟩, ⟨1, _⟩, _ => CommAlgCat.ofHom (degeneracyZero P)
  | ⟨0, _⟩, ⟨2, _⟩, _ => CommAlgCat.ofHom (rename Vars.u)
  | ⟨1, _⟩, ⟨0, _⟩, φ => CommAlgCat.ofHom (faceFromHom P φ)
  | ⟨1, _⟩, ⟨1, _⟩, φ => CommAlgCat.ofHom (term1End P φ)
  | ⟨1, _⟩, ⟨2, _⟩, φ => CommAlgCat.ofHom (degeneracyOneFromHom P φ)
  | ⟨2, _⟩, ⟨0, _⟩, φ => CommAlgCat.ofHom (vertexFromHom P φ)
  | ⟨2, _⟩, ⟨1, _⟩, φ => CommAlgCat.ofHom (faceTwoFromHom P φ)
  | ⟨2, _⟩, ⟨2, _⟩, φ => CommAlgCat.ofHom (term2End P φ)
  | ⟨n + 3, h⟩, _, _ => nomatch h
  | _, ⟨n + 3, h⟩, _ => nomatch h

/-- Slice augmentations of the `1`-truncated algebras. -/
@[expose]
def aug1 (P : Presentation A B ι σ) :
    ∀ i : Fin 2, alg1 P i ⟶ CommAlgCat.of A B
  | ⟨0, _⟩ => CommAlgCat.ofHom (aeval P.val)
  | ⟨1, _⟩ => CommAlgCat.ofHom ((aeval P.val).comp (faceZero P))
  | ⟨n + 2, h⟩ => nomatch h

/-- Slice augmentations of the `2`-truncated algebras. -/
@[expose]
def aug2 (P : Presentation A B ι σ) :
    ∀ i : Fin 3, alg2 P i ⟶ CommAlgCat.of A B
  | ⟨0, _⟩ => CommAlgCat.ofHom (aeval P.val)
  | ⟨1, _⟩ => CommAlgCat.ofHom ((aeval P.val).comp (faceZero P))
  | ⟨2, _⟩ =>
      CommAlgCat.ofHom ((aeval P.val).comp ((faceZero P).comp (faceTwo P 0)))
  | ⟨n + 3, h⟩ => nomatch h

/-- The `1`-truncated objects as arrows to `B`. -/
@[expose]
def over1 (P : Presentation A B ι σ) (i : Fin 2) : Over (CommAlgCat.of A B) :=
  Over.mk (aug1 P i)

/-- The `2`-truncated objects as arrows to `B`. -/
@[expose]
def over2 (P : Presentation A B ι σ) (i : Fin 3) : Over (CommAlgCat.of A B) :=
  Over.mk (aug2 P i)

end

end Algebra.Presentation.LengthTwo
