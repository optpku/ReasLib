/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.LeftDerived

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CharacterHomologyEvaluation

variable {Λ : Type u} [CommRing Λ]

/-- Dualize the actual differentials, reversing their order. -/
def dualShort (S : ShortComplex (ModuleCat.{v} Λ)) :
    ShortComplex (ModuleCat.{v} Λ) :=
  ShortComplex.moduleCatMk (CharacterModule.dual S.g.hom)
    (CharacterModule.dual S.f.hom) (by
      ext χ x
      change χ (S.g (S.f x)) = 0
      rw [S.moduleCat_zero_apply, map_zero])

/-- Choose a cycle representative through the standard kernel/range description.
Only representatives are chosen, never a comparison isomorphism. -/
def representative (S : ShortComplex (ModuleCat.{v} Λ)) (x : S.homology) :
    LinearMap.ker S.g.hom :=
  Quotient.out (S.moduleCatHomologyIso.hom x)

theorem representative_spec (S : ShortComplex (ModuleCat.{v} Λ)) (x : S.homology) :
    (LinearMap.range S.moduleCatToCycles).mkQ (representative S x) =
      S.moduleCatHomologyIso.hom x := by
  exact Quotient.out_eq _

/-- Evaluation on actual representatives of dual cocycles and cycles. -/
def value (S : ShortComplex (ModuleCat.{v} Λ))
    (χ : (dualShort S).homology) (x : S.homology) : AddCircle (1 : ℚ) :=
  (show CharacterModule S.X₂ from (representative (dualShort S) χ).val)
    (representative S x).val

end CharacterHomologyEvaluation
