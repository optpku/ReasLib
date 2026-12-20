/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex

/-!
# Exact sequences for `Tor`

@stack 00M0
@stack 0H7P

This leaf owns the low-degree `Tor`/tensor sequence and the adjacent
five-term segments of the long exact `Tor` sequence. A connecting morphism
is explicit data: the existence theorems provide it, while sequence consumers
can retain the particular boundary morphism relevant to their argument.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

universe u

namespace CategoryTheory.ModuleCat.Tor

variable {R : Type u} [CommRing R]

/-- The five-term `Tor_{n + 1}`/`Tor_n` segment associated to a chosen
connecting morphism for a short complex of `R`-modules. -/
@[stacks 00M0 "Tor exact sequence"]
def succFiveTerm (M : ModuleCat R) {S : ShortComplex (ModuleCat R)} (n : ℕ)
    (δ : (((CategoryTheory.Tor (ModuleCat R) (n + 1)).obj M).obj S.X₃) ⟶
      (((CategoryTheory.Tor (ModuleCat R) n).obj M).obj S.X₁)) :
    ComposableArrows (ModuleCat R) 5 :=
  ComposableArrows.mk₅
    (((CategoryTheory.Tor (ModuleCat R) (n + 1)).obj M).map S.f)
    (((CategoryTheory.Tor (ModuleCat R) (n + 1)).obj M).map S.g)
    δ
    (((CategoryTheory.Tor (ModuleCat R) n).obj M).map S.f)
    (((CategoryTheory.Tor (ModuleCat R) n).obj M).map S.g)

/-- The low-degree `Tor₁`/tensor sequence for an explicit connecting morphism. -/
@[stacks 00M0 "Tor tensor exact sequence"]
def oneTensorSequence (M : ModuleCat R) {S : ShortComplex (ModuleCat R)}
    (δ : (((CategoryTheory.Tor (ModuleCat R) 1).obj M).obj S.X₃) ⟶ (M ⊗ S.X₁)) :
    ComposableArrows (ModuleCat R) 6 :=
  (ComposableArrows.mk₅
      (((CategoryTheory.Tor (ModuleCat R) 1).obj M).map S.g)
      δ
      ((tensorLeft M).map S.f)
      ((tensorLeft M).map S.g)
      (0 : (M ⊗ S.X₃) ⟶ ⊤_ (ModuleCat R))).precomp
    (((CategoryTheory.Tor (ModuleCat R) 1).obj M).map S.f)

end CategoryTheory.ModuleCat.Tor

namespace CategoryTheory.ModuleCat.Tor'

variable {R : Type u} [CommRing R]

/-- The five-term `Tor'_{n + 1}`/`Tor'_n` segment associated to a chosen
connecting morphism for a short complex of `R`-modules. -/
@[stacks 00M0 "Tor exact sequence"]
def succFiveTerm (M : ModuleCat R) {S : ShortComplex (ModuleCat R)} (n : ℕ)
    (δ : (((CategoryTheory.Tor' (ModuleCat R) (n + 1)).obj M).obj S.X₃) ⟶
      (((CategoryTheory.Tor' (ModuleCat R) n).obj M).obj S.X₁)) :
    ComposableArrows (ModuleCat R) 5 :=
  ComposableArrows.mk₅
    (((CategoryTheory.Tor' (ModuleCat R) (n + 1)).obj M).map S.f)
    (((CategoryTheory.Tor' (ModuleCat R) (n + 1)).obj M).map S.g)
    δ
    (((CategoryTheory.Tor' (ModuleCat R) n).obj M).map S.f)
    (((CategoryTheory.Tor' (ModuleCat R) n).obj M).map S.g)

end CategoryTheory.ModuleCat.Tor'
