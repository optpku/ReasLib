/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.CategoryTheory.ObjectProperty.Over.Basic
public import ReasLib.CategoryTheory.Sites.Chaotic
public import ReasLib.Algebra.PolynomialSite
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSite

/-!
# The polynomial site `C_{B/A}` and the morphisms `i`, `π`

The opposite chaotic site of polynomial `A`-algebras over `B` carries the structure
sheaf `O`, the constant sheaf `underline{B}`, and the morphisms of ringed topoi
`i : (Sh(C), underline{B}) ⟶ (Sh(C), O)` and `π : (Sh(C), underline{B}) ⟶ (Sh(*), B)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open RingedSite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace CommAlgCat.Over.Polynomial

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

namespace Site

/-- The chaotic Grothendieck topology on `C_{B/A}`. -/
abbrev topology : GrothendieckTopology (Algebra.PolynomialSite A B) := ⊥

/-- The chaotic topology on `C_{B/A}` is the bottom Grothendieck topology. -/
theorem topology_eq_bot : topology A B = ⊥ := rfl

/-- The chaotic topology on `C_{B/A}` is `GrothendieckTopology.trivial`. -/
theorem topology_eq_trivial :
    topology A B = GrothendieckTopology.trivial (Algebra.PolynomialSite A B) := rfl

/-- The underlying presheaf of `O`, sending `(P, α)` to the source ring `P`. -/
def structurePresheaf : (Algebra.PolynomialSite A B)ᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop (Algebra.PolynomialOver A B) ⋙
    ObjectProperty.Over.forgetDiagram (Algebra.isPolynomialOver A B) ⋙
      forget₂ (CommAlgCat A) CommRingCat

/-- The structure sheaf `O` on `C_{B/A}`, sending `(P, α)` to `P`. -/
def structureSheaf : Sheaf (topology A B) CommRingCat.{u} :=
  ⟨structurePresheaf A B, Presheaf.isSheaf_bot _⟩

/-- The constant sheaf `underline{B}` on `C_{B/A}`. -/
def constantRingSheaf : Sheaf (topology A B) CommRingCat.{u} :=
  ⟨(Functor.const _).obj (CommRingCat.of B), Presheaf.isSheaf_bot _⟩

/-- The sheaf morphism `i♯ : O ⟶ underline{B}` whose component at `(P, α)` is the
augmentation `α : P → B`. -/
def structureSheafMap : structureSheaf A B ⟶ constantRingSheaf A B :=
  ObjectProperty.homMk
    ((forget₂ (CommAlgCat A) CommRingCat).mapCocone
      ((ObjectProperty.Over.forgetCocone (Algebra.isPolynomialOver A B)).whisker
        (unopUnop (Algebra.PolynomialOver A B)))).ι

/-- The point category `*` as `Discrete PUnit`. -/
abbrev pointSite : Type (u + 1) := Discrete PUnit.{u + 2}

/-- The chaotic topology on the point category. -/
abbrev pointTopology : GrothendieckTopology (pointSite) := ⊥

/-- The constant sheaf of rings `B` on the point. -/
def pointRingSheaf : Sheaf (pointTopology) CommRingCat.{u + 1} :=
  ⟨(Functor.const _).obj (CommRingCat.of (ULift.{u + 1} B)), Presheaf.isSheaf_bot _⟩

/-- Evaluation of `O` at a polynomial object recovers the underlying source ring. -/
theorem structureSheaf_obj (X : (Algebra.PolynomialSite A B)ᵒᵖ) :
    (structureSheaf A B).obj.obj X =
      (forget₂ (CommAlgCat A) CommRingCat).obj
        ((unopUnop (Algebra.PolynomialOver A B)).obj X).obj.left := rfl

/-- Evaluation of `underline{B}` is constantly `B`. -/
theorem constantRingSheaf_obj (X : (Algebra.PolynomialSite A B)ᵒᵖ) :
    (constantRingSheaf A B).obj.obj X = CommRingCat.of B := rfl

/-- Components of `i♯` are the Over-structure morphisms `α : P → B`. -/
theorem structureSheafMap_app (X : (Algebra.PolynomialSite A B)ᵒᵖ) :
    (structureSheafMap A B).hom.app X =
      (forget₂ (CommAlgCat A) CommRingCat).map
        ((unopUnop (Algebra.PolynomialOver A B)).obj X).obj.hom := rfl

/-- The universe lift sends a commutative ring `R` to `ULift R`. -/
theorem uliftCommRing_obj (R : CommRingCat.{u}) :
    (RingedSite.Cotangent.uliftCommRing).obj R = CommRingCat.of (ULift.{u + 1} R) := rfl

end Site

end CommAlgCat.Over.Polynomial
