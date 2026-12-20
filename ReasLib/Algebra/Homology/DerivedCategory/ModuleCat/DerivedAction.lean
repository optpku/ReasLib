/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# The regular module action on derived categories

This leaf owns the cochain-level regular-module action and its comparison with the derived tensor
model.

@stack 064M
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedAction

variable {A : Type u} [CommRing A]

/- The regular-module action is built on the ordinary tensor-complex model.  Keeping this
construction here means that derived users need no chapter-local monoidal structure on the
derived category itself. -/

/-- The degree-zero cochain complex attached to a module. -/
@[stacks 064M "degree-zero cochain complex for the regular action"]
abbrev singleComplex (M : ModuleCat A) : CochainComplex (ModuleCat A) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).obj M

/-- Multiplication on the unique surviving first-degree-zero tensor summand. -/
@[stacks 064M "regular-module tensor summand map"]
noncomputable def actionTermMap
    (M : CochainComplex (ModuleCat A) ℤ) (i : ℤ) :
    ((curriedTensor (ModuleCat A)).obj ((singleComplex (ModuleCat.of A A)).X 0)).obj
        (M.X i) ⟶ M.X i :=
  ((HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ)
      (ModuleCat.of A A)).hom ⊗ₘ 𝟙 (M.X i)) ≫
    ModuleCat.ofHom (TensorProduct.lid A (M.X i)).toLinearMap

/-- The regular-module action transported along equality of the complex degree. -/
@[stacks 064M "transported regular-module tensor summand map"]
noncomputable def zeroSummandMap
    (M : CochainComplex (ModuleCat A) ℤ) {q i : ℤ} (hqi : q = i) :
    ((curriedTensor (ModuleCat A)).obj ((singleComplex (ModuleCat.of A A)).X 0)).obj
        (M.X q) ⟶ M.X i :=
  eqToHom
      (congrArg
        (fun k ↦
          ((curriedTensor (ModuleCat A)).obj
            ((singleComplex (ModuleCat.of A A)).X 0)).obj (M.X k)) hqi) ≫
    actionTermMap M i

namespace Complex

end Complex

end CategoryTheory.ModuleCat.DerivedAction
