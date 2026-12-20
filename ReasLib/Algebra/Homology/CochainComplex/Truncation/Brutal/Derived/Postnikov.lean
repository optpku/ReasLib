/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc.Step
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Transport
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Morphism.Finite.System
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Center.NegOnePow

/-!
# Postnikov towers from brutal truncations

The terms of a cochain complex, their differentials and the shifted brutal truncations
give the data for the Postnikov tower in the derived category.
-/

@[expose] public section

open CategoryTheory.Pretriangulated
open DerivedCategory

noncomputable section

universe w v u

namespace CategoryTheory.CochainComplex.Brutal.Derived.Postnikov

variable {A : Type u} [Category.{v} A] [Abelian A]

variable [HasDerivedCategory.{w} A]

/-- The `n`th object of the term row, concentrated in derived degree zero. -/
@[stacks 0D8Z "term object of the brutal Postnikov tower"]
noncomputable abbrev x (K : CochainComplex A ℤ) (n : ℕ) : DerivedCategory A :=
  (DerivedCategory.singleFunctor A (0 : ℤ)).obj (K.X (-(n : ℤ)))

/-- A cochain map induces the map between the `n`th term objects. -/
noncomputable abbrev xMap {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    x K n ⟶ x L n :=
  (DerivedCategory.singleFunctor A (0 : ℤ)).map (f.f (-(n : ℤ)))

/-- The differential in the derived term row. -/
@[stacks 0D8Z "differential of the brutal Postnikov row"]
noncomputable abbrev d (K : CochainComplex A ℤ) (n : ℕ) : x K (n + 1) ⟶ x K n :=
  (DerivedCategory.singleFunctor A (0 : ℤ)).map
    (K.d (-((n : ℤ) + 1)) (-(n : ℤ)))

/-- The `n`th auxiliary object is the `n`th brutal stage shifted by its cutoff. -/
@[stacks 0D8Z "auxiliary object of the brutal Postnikov tower"]
noncomputable abbrev y (K : CochainComplex A ℤ) (n : ℕ) : DerivedCategory A :=
  (Q.obj (Trunc.obj K n))⟦-(n : ℤ)⟧

/-- A cochain map induces the map between the `n`th shifted brutal stages. -/
noncomputable def yMap {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    y K n ⟶ y L n :=
  (Q.map (Trunc.mapApp f n))⟦-(n : ℤ)⟧'

end CategoryTheory.CochainComplex.Brutal.Derived.Postnikov
