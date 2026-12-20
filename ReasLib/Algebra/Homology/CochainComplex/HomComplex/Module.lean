/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Differential

/-!
# Module-valued Hom complexes

The homogeneous maps between two cochain complexes in an `R`-linear preadditive category form a
cochain complex of `R`-modules. This file owns that complex, its degreewise product description,
and its two-variable functoriality. Shift and closed-monoidal comparison files should import this
leaf instead of rebuilding the enriched Hom complex.
@stack 0GWQ
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits
open DifferentialGradedCategory
open CochainComplex.HomComplex
open scoped DifferentialGradedCategory

namespace CochainComplex.HomComplex

section Modules

variable {R : Type w} [CommRing R]

/-- The differential of a cochain complex of `R`-modules, viewed degreewise as a linear map. -/
@[stacks 0A8H "underlying differential of a module cochain complex"]
abbrev underlyingDifferential (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    ∀ n : ℤ, M.X n →ₗ[R] M.X (n + 1) :=
  fun n ↦ (M.d n (n + 1)).hom

end Modules

section Linear

variable (R : Type w) [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

namespace Cochain

end Cochain

/-- The degree-`n` module of the `R`-linear Hom complex `Hom^•(M, N)`. -/
@[stacks 0A8H "degree module of a module-valued Hom complex"]
abbrev moduleFamily (M N : CochainComplex C ℤ) (n : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (Cochain M N n)

/- The scalar ring is explicit in this notation because the same pair of complexes may carry
  several linear structures.  This keeps the notation reusable outside a chapter-local alias. -/
scoped[ModuleComplex] notation:70 "⟪" M:70 ", " N:70 "⟫[" R "]" =>
  CochainComplex.HomComplex.moduleComplex R M N

/-- The family of homogeneous maps whose product describes degree `n` of the Hom complex. -/
@[stacks 0A8H "homogeneous degree family of a Hom complex"]
abbrev degreeFamily (M N : CochainComplex C ℤ) (n : ℤ) (p : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (M.X p ⟶ N.X (p + n))

/-- Assemble a family of homogeneous components into a degree-`n` cochain. -/
@[stacks 0A8H "assemble homogeneous Hom components"]
def familyToCochain (M N : CochainComplex C ℤ) (n : ℤ)
    (f : ∀ p : ℤ, M.X p ⟶ N.X (p + n)) : Cochain M N n :=
  Cochain.mk fun p _q hpq ↦ f p ≫ eqToHom (congrArg N.X hpq)

/-- Read the canonical homogeneous component family from a degree-`n` cochain. -/
@[stacks 0A8H "read homogeneous Hom components"]
def cochainToFamily (M N : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain M N n) (p : ℤ) : M.X p ⟶ N.X (p + n) :=
  z.v p (p + n) rfl

end Linear

end CochainComplex.HomComplex
