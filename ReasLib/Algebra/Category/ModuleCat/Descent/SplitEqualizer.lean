/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Retraction
public import ReasLib.Algebra.Category.ModuleCat.Descent.BaseExtension
public import ReasLib.Algebra.Category.ModuleCat.Descent.Diagram
public import ReasLib.RingTheory.Algebra.TensorProduct.Multiplication
public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The split equalizer attached to module descent data

This file gives names to the three additive maps in the descent equalizer and to the two
tensor-multiplication retractions.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

namespace ModuleCat.DescentData.SplitEqualizer

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

open ChangeOfRings

/-- The unique module component of a descent datum along `algebraMap R S`. -/
abbrev component (D : ModuleCat.DescentData (algebraMap R S)) : ModuleCat.{u} S :=
  D.obj PUnit.unit

/-- The zeroth coface `S ⟶ S ⊗[R] S`, inserting `1` on the left. -/
def squareZero (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S →+* S ⊗[R] S :=
  Algebra.TensorProduct.includeRight.toRingHom

/-- The first coface `S ⟶ S ⊗[R] S`, inserting `1` on the right. -/
def squareOne (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S →+* S ⊗[R] S :=
  Algebra.TensorProduct.includeLeftRingHom

/-- The zeroth coface from the tensor square to the left-associated tensor cube. -/
def cubeZero (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S ⊗[R] S →+* (S ⊗[R] S) ⊗[R] S :=
  (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id R S)).toRingHom

/-- The first coface from the tensor square to the left-associated tensor cube. -/
def cubeOne (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S ⊗[R] S →+* (S ⊗[R] S) ⊗[R] S :=
  (Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S) (AlgHom.id R S)).toRingHom

/-- The second coface from the tensor square to the left-associated tensor cube. -/
def cubeTwo (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S ⊗[R] S →+* (S ⊗[R] S) ⊗[R] S :=
  Algebra.TensorProduct.includeLeftRingHom

/-- Multiplication of the first two tensor factors,
`σ₀¹ : (S ⊗[R] S) ⊗[R] S ⟶ S ⊗[R] S`. -/
def sigmaOne (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    (S ⊗[R] S) ⊗[R] S →+* S ⊗[R] S :=
  (Algebra.TensorProduct.map (Algebra.TensorProduct.lmul' R) (AlgHom.id R S)).toRingHom

/-- The lower arrow of the parallel pair in the descent equalizer. -/
def lower (D : ModuleCat.DescentData (algebraMap R S)) :
    AddCommGrpCat.of (ModuleCat.ExtendScalars.obj'
        (squareOne R S) (component D)) ⟶
      AddCommGrpCat.of (ModuleCat.ExtendScalars.obj'
        ((cubeOne R S).comp (squareOne R S))
        (component D)) :=
  ModuleCat.DescentDiagram.lower
    (squareOne R S) ((cubeOne R S).comp (squareOne R S))
    (cubeOne R S) (component D) rfl

end ModuleCat.DescentData.SplitEqualizer
