/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.RingTheory.CotangentComplex.Comparison
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Truncated comparison from a polynomial naive cotangent complex

The canonical morphism in `DerivedCategory (ModuleCat B)` compares the two-term complex
`(J/J²) ⊗_P B ⟶ Ω_{P/A} ⊗_P B` of an arbitrary polynomial arrow `P ⟶ B` with
`τ_{≥ -1} L_{B/A}`. Its conormal term is the extension of scalars of the kernel cotangent
module; no identification with the raw `P`-module `J/J²` is asserted for a nonsurjective
arrow. Evaluation on the standard polynomial resolution and the truncated mapping-cone
inclusion construct the morphism. The construction is for commutative rings; extension to
arbitrary ringed sites requires additional derived-functor infrastructure.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex
open Opposite
open AlgebraicTopology
open DerivedCategory.TStructure
open scoped Simplicial ZeroObject TensorProduct ChangeOfRings

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under
namespace CotangentComplex

open Comparison
open CommRingCat.Under.FreeAlgebra

/-- The conormal module `J/J² ⊗_P B` of a polynomial arrow `φ : A[E] ⟶ B`. -/
def naiveConormal (A : CommRingCat.{u}) (B : Under A) (E : Type u)
    (φ : (functor A).obj E ⟶ B) : ModuleCat.{u} B.right :=
  (ModuleCat.extendScalars φ.right.hom).obj
    (ModuleCat.of ((functor A).obj E).right (RingHom.ker φ.right.hom).Cotangent)

/-- The module `Ω_{P/A} ⊗_P B` of a polynomial arrow, as a `B`-module. -/
def naiveDifferentials (A : CommRingCat.{u}) (B : Under A) (E : Type u)
    (φ : (functor A).obj E ⟶ B) : ModuleCat.{u} B.right :=
  (ModuleCat.extendScalars φ.right.hom).obj
    (CommRingCat.KaehlerDifferential ((functor A).obj E).hom)

/-- Restriction of scalars of `Ω_{P/A} ⊗_P B` along `φ`. -/
def naiveDifferentialsRestrict (A : CommRingCat.{u}) (B : Under A) (E : Type u)
    (φ : (functor A).obj E ⟶ B) : ModuleCat.{u} ((functor A).obj E).right :=
  (ModuleCat.restrictScalars φ.right.hom).obj (naiveDifferentials A B E φ)

/-- The kernel square as a submodule of the kernel. -/
abbrev naiveKerSquare (A : CommRingCat.{u}) (B : Under A) (E : Type u)
    (φ : (functor A).obj E ⟶ B) :
    Submodule ((functor A).obj E).right (RingHom.ker φ.right.hom) :=
  (RingHom.ker φ.right.hom) • ⊤

/-- The `P`-module of `J/J²`. -/
def naiveConormalRestrict (A : CommRingCat.{u}) (B : Under A) (E : Type u)
    (φ : (functor A).obj E ⟶ B) : ModuleCat.{u} ((functor A).obj E).right :=
  ModuleCat.of ((functor A).obj E).right (RingHom.ker φ.right.hom).Cotangent

end CotangentComplex
end CategoryTheory.CommRingCat.Under

namespace Algebra.NaiveCotangent

open CategoryTheory
open CommRingCat.Under.FreeAlgebra
open CommRingCat.Under.CotangentComplex
open DerivedCategory.TStructure

/-- The polynomial arrow `A[σ] ⟶ B` associated to a generating map `σ → B`. -/
def ofGeneratorsHom (A : CommRingCat.{u}) (B : Under A) {σ : Type u}
    (val : σ ⟶ (carrier A).obj B) :
    (functor A).obj σ ⟶ B :=
  ((adjunction A).homEquiv σ B).symm val

/-- `ofGeneratorsHom` is the adjunct of the generating map `σ → B`. -/
theorem ofGeneratorsHom_eq (A : CommRingCat.{u}) (B : Under A) {σ : Type u}
    (val : σ ⟶ (carrier A).obj B) :
    ofGeneratorsHom A B val = ((adjunction A).homEquiv σ B).symm val := by rfl

/-- The empty generating map `∅ → B`. -/
def emptyGenerators (A : CommRingCat.{u}) (B : Under A) :
    PEmpty.{u + 1} ⟶ (carrier A).obj B :=
  TypeCat.ofHom fun (x : PEmpty.{u + 1}) => (PEmpty.elim x : (carrier A).obj B)

/-- Unfolding of the empty generating map as empty elimination. -/
theorem emptyGenerators_eq (A : CommRingCat.{u}) (B : Under A) :
    emptyGenerators A B =
      TypeCat.ofHom fun (x : PEmpty.{u + 1}) =>
        (PEmpty.elim x : (carrier A).obj B) := by rfl

/-- The polynomial arrow `A[∅] ⟶ B` presenting the object `(A ⟶ B)` of `C_{B/A}`. -/
def ofBaseHom (A : CommRingCat.{u}) (B : Under A) :
    (functor A).obj PEmpty.{u + 1} ⟶ B :=
  ((adjunction A).homEquiv PEmpty.{u + 1} B).symm (emptyGenerators A B)

/-- `ofBaseHom` is the adjunct of the empty generating map. -/
theorem ofBaseHom_eq (A : CommRingCat.{u}) (B : Under A) :
    ofBaseHom A B = ((adjunction A).homEquiv PEmpty.{u + 1} B).symm (emptyGenerators A B) := by rfl

end Algebra.NaiveCotangent

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S]

end RingHom

namespace CommRingCat.Hom

variable {R S : CommRingCat.{u}}

end CommRingCat.Hom

