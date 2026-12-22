/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# A displayed cell replacement of an unbounded complex of modules

Given a map of complexes `φ : F ⟶ K`, attach in degree `n` the free module on the pairs `(x, y)`
with `x ∈ K^n`, `y ∈ F^{n+1}`, `dx = φ(y)` and `dy = 0`. The new differential sends the
generator to `y` and the new augmentation sends it to `x`. Starting from zero and taking the
sequential colimit gives an explicit semi-free complex with its specified augmentation to the
original (arbitrary, unbounded) input. No complex, map or generator is selected from a
resolution-existence theorem.

The free modules have coefficients `Shrink.{v} R`, so the construction lives in
`ModuleCat.{v} R` whenever `R` is `v`-small; this holds automatically when `v` is at least the
universe of `R`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe v u

namespace ModuleCat.CellReplacement

variable {R : Type u} [Ring R] [Small.{v} R]

/-- Unbounded cochain complexes of `R`-modules. -/
abbrev Complex (R : Type u) [Ring R] := CochainComplex (ModuleCat.{v} R) ℤ

variable {F K : Complex.{v} R} (φ : F ⟶ K)

/-- The literal attaching data: a target element together with a source cycle bounding it. -/
structure Cell (n : ℤ) : Type v where
  /-- The coordinate sent to the original target by the augmentation. -/
  x : K.X n
  /-- The coordinate hit by the differential of the new generator. -/
  y : F.X (n + 1)
  dx : (K.d n (n + 1)).hom x = (φ.f (n + 1)).hom y
  dy : (F.d (n + 1) ((n + 1) + 1)).hom y = 0

/-- The free `R`-module on the cells, with `v`-small coefficients. -/
def freeCells (n : ℤ) : ModuleCat.{v} R := ModuleCat.of R (Cell φ n →₀ Shrink.{v} R)

/-- The standard basis of the free module on the cells. -/
def cellBasis (n : ℤ) : Module.Basis (Cell φ n) R (freeCells φ n) :=
  ⟨Finsupp.mapRange.linearEquiv (Shrink.linearEquiv R R)⟩

/-- Send each free generator to its target coordinate `x`. -/
def evaluateX (n : ℤ) : freeCells φ n ⟶ K.X n :=
  ModuleCat.ofHom ((cellBasis φ n).constr ℕ fun c => c.x)

/-- Send each free generator to its boundary coordinate `y`. -/
def evaluateY (n : ℤ) : freeCells φ n ⟶ F.X (n + 1) :=
  ModuleCat.ofHom ((cellBasis φ n).constr ℕ fun c => c.y)

/-- The term of the attached-cell complex: old term plus the new free generators. -/
def nextTerm (n : ℤ) : ModuleCat.{v} R := F.X n ⊞ freeCells φ n

/-- The attached-cell differential: old differential on the first summand, the specified `y`
on the new generators, and no new-component contribution. -/
def nextDifferential (n : ℤ) : nextTerm φ n ⟶ nextTerm φ (n + 1) :=
  biprod.desc (F.d n (n + 1) ≫ biprod.inl) (evaluateY φ n ≫ biprod.inl)

/-- A stage stores its actual complex and its actual map to the original `K`. -/
structure Stage (K : Complex.{v} R) where
  /-- The stage complex. -/
  complex : Complex.{v} R
  /-- The stage augmentation. -/
  augmentation : complex ⟶ K

/-- The zero seed stage. -/
def seed (K : Complex.{v} R) : Stage K := ⟨0, 0⟩

/-! ### Functoriality through the actual cell coordinates -/

section Functorial

variable {F' K' : Complex.{v} R} {ψ : F' ⟶ K'}

end Functorial

/-- A map of stages stores its actual complex map and augmentation square. -/
structure StageMap {K K' : Complex.{v} R} (g : K ⟶ K') (s : Stage K) (t : Stage K') where
  /-- The map of stage complexes. -/
  hom : s.complex ⟶ t.complex
  comm : hom ≫ t.augmentation = s.augmentation ≫ g

variable {K K' : Complex.{v} R}

/-- The zero seed stage carries the zero map to the corresponding zero seed. -/
def seedMap (g : K ⟶ K') : StageMap g (seed K) (seed K') where
  hom := 0
  comm := by
    simp [seed]
    exact Limits.zero_comp

end ModuleCat.CellReplacement
