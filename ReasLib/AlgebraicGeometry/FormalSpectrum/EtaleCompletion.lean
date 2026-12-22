/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.Topology.Category.TopCommRingCat
public import ReasLib.RingTheory.Etale.Category
public import ReasLib.RingTheory.Topology.WeakIdealCompletion.Map
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.FormalSpectrum.QuotientDiagram

/-!
# Étale completions and formal spectra

The category of completed étale algebras has continuous algebra homomorphisms
as morphisms. Formal spectrum acts contravariantly on these maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalRing
open AlgebraicGeometry.FormalAlgebraicSpace

noncomputable section

universe u

namespace CommAlgCat

variable (B : Type u) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

/-- Weak-ideal completions of étale algebras, with all continuous algebra homomorphisms.
Objects retain an étale presentation; morphisms depend only on their completed algebras. -/
abbrev EtaleCompletion :=
  InducedCategory (Under (TopCommRingCat.of B))
    (fun A : Etale.{u} B =>
      Under.mk (X := TopCommRingCat.of B)
        (Y := TopCommRingCat.of (weakIdealCompletion B A))
        ⟨algebraMap B (weakIdealCompletion B A), TopologicalRing.continuous_algebraMap B A⟩)

/-- An étale algebra determines its actual weak-ideal completion as a categorical object. -/
def EtaleCompletion.of (A : Type u) [CommRing A] [Algebra B A]
    [Algebra.Etale B A] : EtaleCompletion B :=
  Etale.of B A

variable {B}

/-- Morphisms between completed étale algebras are precisely continuous ring
homomorphisms commuting with the structural maps from the base ring. -/
def EtaleCompletion.homEquiv (A A' : EtaleCompletion B) :
    (A ⟶ A') ≃
      {φ : weakIdealCompletion B A.obj →+* weakIdealCompletion B A'.obj //
        Continuous φ ∧
          φ.comp (algebraMap B (weakIdealCompletion B A.obj)) =
            algebraMap B (weakIdealCompletion B A'.obj)} where
  toFun f := ⟨f.hom.right.val, f.hom.right.property,
    congrArg Subtype.val (Under.w f.hom)⟩
  invFun φ := InducedCategory.homMk
    (Under.homMk ⟨φ.val, φ.property.1⟩ (Subtype.ext φ.property.2))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

end CommAlgCat

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

open TopologicalRing

variable {S : Scheme.{u}} {B : Type u} [CommRing B] [TopologicalSpace B]

/-- The structure morphism `Spec((A)^∧) ⟶ S` of the weak-ideal completion of a
`B`-algebra, obtained by composing `Spec` of `B → (A)^∧` with the structure
morphism of `B`. -/
def specHom_weakIdealCompletion (hB : Spec (.of B) ⟶ S) (A : Type u)
    [CommRing A] [Algebra B A] :
    Spec (.of (weakIdealCompletion B A)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap B (weakIdealCompletion B A))) ≫ hB

/-- `specHom_weakIdealCompletion` is `Spec` of the algebra map `B → (A)^∧`
followed by the structure morphism of `B`. -/
theorem specHom_weakIdealCompletion_comp (hB : Spec (.of B) ⟶ S) (A : Type u)
    [CommRing A] [Algebra B A] :
    specHom_weakIdealCompletion hB A =
      Spec.map (CommRingCat.ofHom (algebraMap B (weakIdealCompletion B A))) ≫ hB :=
  rfl

/-- Algebra homomorphisms induce maps of completed spectra over the base scheme. -/
theorem specHom_weakIdealCompletion_map [TopologicalRing.IsWeaklyAdmissibleRing B]
    (hB : Spec (.of B) ⟶ S) {A A' : Type u} [CommRing A] [Algebra B A]
    [CommRing A'] [Algebra B A'] (f : A →ₐ[B] A') :
    Spec.map (CommRingCat.ofHom (weakIdealCompletion.map f)) ≫
        specHom_weakIdealCompletion hB A = specHom_weakIdealCompletion hB A' :=
  by
    have h : (weakIdealCompletion.map f).comp
        (algebraMap B (weakIdealCompletion B A)) =
          algebraMap B (weakIdealCompletion B A') := by
      ext b
      apply Subtype.ext
      funext I
      change Ideal.Quotient.mk _ (f (algebraMap B A b)) =
        Ideal.Quotient.mk _ (algebraMap B A' b)
      rw [f.commutes]
    dsimp only [specHom_weakIdealCompletion]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

end AlgebraicGeometry.AffineFormalAlgebraicSpace

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

variable {S : Scheme.{u}} {B : Type u} [CommRing B] [TopologicalSpace B]
  [TopologicalRing.IsWeaklyAdmissibleRing B] (hB : Spec (.of B) ⟶ S)
  [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]

end AlgebraicGeometry.AffineFormalAlgebraicSpace

namespace AlgebraicGeometry.FormalAlgebraicSpace

open AlgebraicGeometry.AffineFormalAlgebraicSpace

end AlgebraicGeometry.FormalAlgebraicSpace

