/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.DegreewiseSplitQuotient
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Octahedra from degreewise-split quotient rows

This file turns a degreewise-split quotient row of cochain complexes into its canonical triangle in
the homotopy category and packages the octahedron associated to two composable rows.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated ComplexShape

universe v u

namespace HomologicalComplex.DegreewiseSplitQuotient

variable {C : Type u} [Category.{v} C]

section Preadditive

variable [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable {A B D : CochainComplex C ℤ} {f : A ⟶ B}

/-- The owner triangle of a degreewise-split quotient in the homotopy category. -/
noncomputable abbrev triangleh (S : DegreewiseSplitQuotient f) :
    Triangle (HomotopyCategory C (up ℤ)) :=
  CochainComplex.trianglehOfDegreewiseSplit S.shortComplex S.splitting

/-- The owner triangle, normalized so that its first map visibly comes from the given morphism. -/
noncomputable abbrev triangle (S : DegreewiseSplitQuotient f) :
    Triangle (HomotopyCategory C (up ℤ)) :=
  Triangle.mk ((HomotopyCategory.quotient C (up ℤ)).map f)
    S.triangleh.mor₂ S.triangleh.mor₃

end Preadditive

section Abelian

variable [Abelian C]
variable {A B D : CochainComplex C ℤ} {f : A ⟶ B}

/-- Compose two explicit families of degreewise retractions. -/
def splitMonoComp {A B D : CochainComplex C ℤ} {α : A ⟶ B} {β : B ⟶ D}
    (hα : ∀ n : ℤ, SplitMono (α.f n)) (hβ : ∀ n : ℤ, SplitMono (β.f n)) :
    ∀ n : ℤ, SplitMono ((α ≫ β).f n) :=
  fun n ↦ (hα n).comp (hβ n)

end Abelian

end HomologicalComplex.DegreewiseSplitQuotient
