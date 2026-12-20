/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.ChainShift
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degreewise Split Short Complexes of Chain Complexes

This file supplies the chain-complex counterpart of `CochainComplex.homOfDegreewiseSplit`.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe v u

namespace ChainComplex

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace homOfDegreewiseSplit

/-- The unshifted coordinate of the degree-`n` connecting map associated to a degreewise
splitting of a short complex of chain complexes. -/
@[stacks 011D "chain degreewise connecting-map coordinate"]
def coordinate (S : ShortComplex (ChainComplex C ℤ))
    (σ : ShortComplex.DegreewiseSplitting S) (n : ℤ) :
    S.X₃.X n ⟶ S.X₁.X (n - 1) :=
  (σ n).s ≫ S.X₂.d n (n - 1) ≫ (σ (n - 1)).r

end homOfDegreewiseSplit

namespace homOfDegreewiseSplit

end homOfDegreewiseSplit

end

end ChainComplex

namespace CategoryTheory.ShortComplex.DegreewiseSplitting

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {S T : ShortComplex (ChainComplex C ℤ)}

/-- The degree-`n` middle map induced by compatible maps on the outer terms of two degreewise
split short complexes. -/
@[stacks 01A3 "middle map between degreewise split short complexes"]
def middleApp (σ : DegreewiseSplitting S) (τ : DegreewiseSplitting T)
    (left : S.X₁ ⟶ T.X₁) (right : S.X₃ ⟶ T.X₃) (n : ℤ) :
    S.X₂.X n ⟶ T.X₂.X n :=
  ((σ n).r ≫ left.f n ≫ T.f.f n : S.X₂.X n ⟶ T.X₂.X n) +
    (S.g.f n ≫ right.f n ≫ (τ n).s : S.X₂.X n ⟶ T.X₂.X n)

namespace BoundaryHom

end BoundaryHom

end

end CategoryTheory.ShortComplex.DegreewiseSplitting

namespace CategoryTheory.ShortComplex.ShortExact

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex (ChainComplex C ℤ)}

/-- A short exact sequence of chain complexes together with a section in every degree determines
the corresponding family of degreewise splittings. -/
@[stacks 011D "degreewise splitting induced by sections"]
noncomputable def splittingOfSection (hS : S.ShortExact)
    (s : ∀ n : ℤ, S.X₃.X n ⟶ S.X₂.X n)
    (hs : ∀ n : ℤ, s n ≫ S.g.f n = 𝟙 (S.X₃.X n)) :
    DegreewiseSplitting S :=
  fun n ↦
    Splitting.ofExactOfSection (S.degreewise n)
      (((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n).exact)
      (s n) (hs n)
      (((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n).mono_f)

namespace splittingOfSection

end splittingOfSection

end

end CategoryTheory.ShortComplex.ShortExact
