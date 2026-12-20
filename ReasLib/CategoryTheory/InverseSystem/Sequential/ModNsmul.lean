/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.InverseSystem.Sequential.EventuallyConstant

/-!
# Nsmul reductions of sequential inverse systems

The reduction maps are induced by scalar multiplication and cokernel projections.
Eventual constancy retains an exponent-dependent stabilization bound.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open CategoryTheory.Sheaf

noncomputable section

universe u v

namespace CategoryTheory.Limits

/-- The cokernel of multiplication by `n` on an object of a preadditive category. -/
abbrev nsmulCokernel {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C]
    (X : C) (n : ℕ) : C :=
  cokernel (n • 𝟙 X)

/-- The map of nsmul cokernels induced by a morphism of objects. -/
def nsmulCokernelMap {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C]
    {X Y : C} (n : ℕ) (f : X ⟶ Y) :
    nsmulCokernel X n ⟶ nsmulCokernel Y n :=
  cokernel.map (n • 𝟙 X) (n • 𝟙 Y) f f
    ((nsmul_comp (𝟙 X) f n).trans
      ((congrArg (fun h => n • h) ((Category.id_comp f).trans (Category.comp_id f).symm)).trans
        (comp_nsmul f (𝟙 Y) n).symm))

/-- The canonical reduction `coker ((b * m) • 𝟙 X) ⟶ coker (b • 𝟙 X)` along `m • 𝟙 X`. -/
def nsmulCokernelReduce {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C]
    (X : C) (m b : ℕ) :
    nsmulCokernel X (b * m) ⟶ nsmulCokernel X b :=
  cokernel.map ((b * m) • 𝟙 X) (b • 𝟙 X) (m • 𝟙 X) (𝟙 X)
    ((Category.comp_id ((b * m) • 𝟙 X)).trans
      ((mul_nsmul (𝟙 X) b m).trans
        ((congrArg (fun h => m • h) (Category.id_comp (b • 𝟙 X)).symm).trans
          (nsmul_comp (𝟙 X) (b • 𝟙 X) m).symm)))

end CategoryTheory.Limits

namespace CategoryTheory.SequentialInverseSystem

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C]

/-- The object `G_n / ℓ^{k+1} G_n` at a 0-based stage. -/
def modNsmulFamily (G : SequentialInverseSystem C) (ℓ k n : ℕ) : C :=
  nsmulCokernel (G.family n) (ℓ ^ (k + 1))

/-- The successor map `G_{n+1} / ℓ^{k+1} G_{n+1} ⟶ G_n / ℓ^{k+1} G_n`. -/
def modNsmulStepMap (G : SequentialInverseSystem C) (ℓ k n : ℕ) :
    modNsmulFamily G ℓ k (n + 1) ⟶ modNsmulFamily G ℓ k n :=
  nsmulCokernelMap (ℓ ^ (k + 1)) (G.stepMap n)

/-- The inverse system of nsmul cokernels `G_n / ℓ^{k+1} G_n`. -/
def modNsmulSystem (G : SequentialInverseSystem C) (ℓ k : ℕ) :
    SequentialInverseSystem C :=
  Functor.ofOpSequence (modNsmulStepMap G ℓ k)

/-- The source-indexed reduction `G_n / ℓ^k G_n`. -/
abbrev modNsmulComponent (G : SequentialInverseSystem C) (ℓ : ℕ) (k n : ℕ+) : C :=
  (G.modNsmulSystem ℓ k.natPred).family n.natPred

/-- The pointwise reduction `G_n / ℓ^{k+2} G_n ⟶ G_n / ℓ^{k+1} G_n`. -/
def modNsmulReduceApp (G : SequentialInverseSystem C) (ℓ k n : ℕ) :
    modNsmulFamily G ℓ (k + 1) n ⟶ modNsmulFamily G ℓ k n :=
  nsmulCokernelReduce (G.family n) ℓ (ℓ ^ (k + 1))

/-- Eventual constancy of every reduced system `G / ℓ^{k+1} G`. -/
def IsEventuallyConstantModNsmul (G : SequentialInverseSystem C) (ℓ : ℕ) : Prop :=
  ∀ k, ∃ N, (G.modNsmulSystem ℓ k).IsEventuallyConstantTo (op N)

end CategoryTheory.SequentialInverseSystem
