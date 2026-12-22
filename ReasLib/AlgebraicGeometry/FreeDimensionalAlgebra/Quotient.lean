/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GeneralLinear.UnitFixing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FunctorPoints
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.HomSize
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Saturation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.UniversalFiniteFree.Points
public import ReasLib.RingTheory.Algebra.FreeDimensional.Action

/-!
# The conjugation action of G on the universal free-algebra scheme

The conjugation formula `a(g, m) = g⁻¹ ∘ m ∘ (g ⊗ g)` is a right action
of `G`. We realize it as a left action of the opposite group algebraic space, so
that the action groupoid composes using the opposite product. The associated
quotient stack is `[X/G]`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CartesianMonoidalCategory MonoidalCategory
open AlgebraicGeometry.GroupAlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GLFixOne

/-- The universe-`u` model of the universal free-algebra base scheme. -/
def baseScheme (d : ℕ) [NeZero d] : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} (UniversalFiniteFreeAlgebra.CoefficientRing ⟨d, Nat.pos_of_neZero d⟩)))

/-- `baseScheme d` is the spectrum of the universe-lifted coefficient ring. -/
theorem baseScheme_eq (d : ℕ) [NeZero d] :
    baseScheme d =
      Spec (CommRingCat.of (ULift.{u} (UniversalFiniteFreeAlgebra.CoefficientRing ⟨d, Nat.pos_of_neZero d⟩))) :=
  rfl

/-- The universe-`u` model of the universal finite free family. -/
def familyScheme (d : ℕ) [NeZero d] : Scheme.{u} :=
  Spec (@CommRingCat.of
    (ULift.{u} (UniversalFiniteFreeAlgebra.UniversalAlgebra ⟨d, Nat.pos_of_neZero d⟩))
    (@ULift.commRing _ (UniversalFiniteFreeAlgebra.instCommRing ⟨d, Nat.pos_of_neZero d⟩)))

/-- The ring homomorphism underlying the universal projection, lifted to universe `u`. -/
def structureMapULift (d : ℕ) [NeZero d] :=
  @RingHom.ulift.{u, u} _ _ inferInstance
    (UniversalFiniteFreeAlgebra.instCommRing ⟨d, Nat.pos_of_neZero d⟩)
    (UniversalFiniteFreeAlgebra.structureMap ⟨d, Nat.pos_of_neZero d⟩).hom

/-- The universal finite free projection in universe `u`. -/
def projection (d : ℕ) [NeZero d] : familyScheme d ⟶ baseScheme d :=
  Spec.map (@CommRingCat.ofHom _ _ inferInstance
    (@ULift.commRing _ (UniversalFiniteFreeAlgebra.instCommRing ⟨d, Nat.pos_of_neZero d⟩))
    (structureMapULift d))

/-- The universal free-algebra scheme as an object over `Scheme.specULiftZ`. -/
def baseOver (d : ℕ) [NeZero d] : Over Scheme.specULiftZ :=
  Over.mk (specULiftZIsTerminal.from (baseScheme d))

/-- The structure morphism of `baseOver d` is the unique map to `Scheme.specULiftZ`. -/
theorem baseOver_hom (d : ℕ) [NeZero d] :
    (baseOver d).hom = specULiftZIsTerminal.from (baseScheme d) :=
  rfl

/-- The universal free-algebra scheme as an algebraic space over `Scheme.specULiftZ`. -/
def baseSpaceLeft (d : ℕ) [NeZero d] : AlgebraicSpace Scheme.specULiftZ :=
  AlgebraicSpace.ofOver (baseOver d)

/-- Convert a `T`-point of `baseSpaceLeft d` to a morphism of schemes over `Scheme.specULiftZ`. -/
def classifying {d : ℕ} [NeZero d] {T : Over Scheme.specULiftZ}
    (x : AlgebraicSpace.ofOver T ⟶ baseSpaceLeft d) : T ⟶ baseOver d :=
  yonedaEquiv x

/-- `classifying` is the Yoneda equivalent of a morphism of representable algebraic spaces. -/
theorem classifying_eq {d : ℕ} [NeZero d] {T : Over Scheme.specULiftZ}
    (x : AlgebraicSpace.ofOver T ⟶ baseSpaceLeft d) :
    classifying x = yonedaEquiv x :=
  rfl

/-- Convert a `T`-point of `space d` to a morphism of schemes over `Scheme.specULiftZ`. -/
def classifyingGroup {d : ℕ} [NeZero d] {T : Over Scheme.specULiftZ}
    (g : AlgebraicSpace.ofOver T ⟶ space d) : T ⟶ groupOver d :=
  yonedaEquiv g

/-- `classifyingGroup` is the Yoneda equivalent of a morphism of representable algebraic
spaces. -/
theorem classifyingGroup_eq {d : ℕ} [NeZero d] {T : Over Scheme.specULiftZ}
    (g : AlgebraicSpace.ofOver T ⟶ space d) :
    classifyingGroup g = yonedaEquiv g :=
  rfl

end AlgebraicGeometry.GLFixOne
