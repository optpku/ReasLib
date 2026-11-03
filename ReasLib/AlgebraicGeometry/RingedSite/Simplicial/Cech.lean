/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Embedding.Connect
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.Resolution
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Čech cochain of an `O`-module on a morphism diagram of sites

Applying `Hom(-, F)` to the simplicial object
`n ↦ g_{n!} O_n` and its augmentation to `O` produces the canonical cochain
`0 → Hom(O, F) → Hom(g_{0!} O_0, F) → Hom(g_{1!} O_1, F) → ⋯`, equivalently
`0 → Γ(C_total, F) → Γ(C_0, F_0) → Γ(C_1, F_1) → ⋯`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex RingedSite
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]
variable [UnivLE.{max u v, w}]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [∀ n, HasSheafify ((J n).toGrothendieck) (Type w)]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

variable [∀ n, HasSheafify ((J n).toGrothendieck) AddCommGrpCat.{w}]

variable [∀ n, ((J n).toGrothendieck).WEqualsLocallyBijective AddCommGrpCat.{w}]

end CategoryTheory.SimplicialSites
