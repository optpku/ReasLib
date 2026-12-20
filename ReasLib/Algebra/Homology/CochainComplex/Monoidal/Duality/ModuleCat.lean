/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Duality.Module

/-!
# Exact pairings of module cochain complexes

An exact pairing of module cochain complexes restricts on total degree zero to exact pairings of
opposite homogeneous degrees.  This file owns the concrete diagonal projection and the resulting
degreewise pairing, together with boundedness, finite-projectivity, and linear-dual consequences.
The pairing is passed explicitly, so consumers do not need temporary instances.

@stack 0FNK
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ComplexShape HomologicalComplex

namespace CategoryTheory.CochainComplex.Duality

variable {R : Type u} [CommRing R]
variable {M N : CochainComplex (ModuleCat R) ℤ}

/-- The tensor summand in bidegree `(i,j)`. -/
@[stacks 0FNK "tensor summand in a totalized module complex"]
abbrev tensorSummand
    (M N : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) : ModuleCat R :=
  ((curriedTensor (ModuleCat R)).obj (M.X i)).obj (N.X j)

/-- Projection from total tensor degree zero to the summand in bidegree `(n,-n)`. -/
@[stacks 0FNK "diagonal projection from a tensor totalization"]
noncomputable def diagonalProjection
    (M N : CochainComplex (ModuleCat R) ℤ) (n : ℤ) :
    ((M ⊗ N).X 0) ⟶ tensorSummand M N n (-n) :=
  HomologicalComplex.mapBifunctorDesc fun i j _ ↦
    if hi : i = n then
      if hj : j = -n then
        eqToHom (congrArg₂ (tensorSummand M N) hi hj)
      else 0
    else 0

/-- The degree-`(n,-n)` coevaluation extracted from an exact pairing of cochain complexes. -/
@[stacks 0FNK "degreewise coevaluation of an exact pairing"]
noncomputable def degreewiseCoevaluation
    (p : ExactPairing M N) (n : ℤ) :
    𝟙_ (ModuleCat R) ⟶ (M.X n ⊗ N.X (-n) : ModuleCat R) :=
  (singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ (ModuleCat R))).inv ≫
    p.coevaluation'.f 0 ≫ diagonalProjection M N n

/-- The degree-`(-n,n)` evaluation extracted from an exact pairing of cochain complexes. -/
@[stacks 0FNK "degreewise evaluation of an exact pairing"]
noncomputable def degreewiseEvaluation
    (p : ExactPairing M N) (n : ℤ) :
    (N.X (-n) ⊗ M.X n : ModuleCat R) ⟶ 𝟙_ (ModuleCat R) :=
  ιTensorObj N M (-n) n 0 (neg_add_cancel n) ≫
    p.evaluation'.f 0 ≫
      (singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ (ModuleCat R))).hom

/-- The coevaluation at degree `-n`, reindexed so that its second term is literally `N^n`. -/
@[stacks 0FNK "reindexed degreewise coevaluation"]
noncomputable def degreewiseNegCoevaluation (p : ExactPairing M N) (n : ℤ) :
    𝟙_ (ModuleCat R) ⟶ (M.X (-n) ⊗ N.X n : ModuleCat R) :=
  degreewiseCoevaluation p (-n) ≫
    (𝟙 (M.X (-n) : ModuleCat R) ⊗ₘ eqToHom (congrArg N.X (neg_neg n)))

/-- The evaluation at degree `-n`, reindexed so that its first term is literally `N^n`. -/
@[stacks 0FNK "reindexed degreewise evaluation"]
noncomputable def degreewiseNegEvaluation (p : ExactPairing M N) (n : ℤ) :
    (N.X n ⊗ M.X (-n) : ModuleCat R) ⟶ 𝟙_ (ModuleCat R) :=
  (eqToHom (congrArg N.X (neg_neg n)).symm ⊗ₘ 𝟙 (M.X (-n) : ModuleCat R)) ≫
    degreewiseEvaluation p (-n)

/-- Evaluation in degree `n` identifies `N^n` with a functional on `M^{-n}`. -/
@[stacks 0FNK "degreewise map to the linear dual"]
noncomputable def rightTermHom (p : ExactPairing M N) (n : ℤ) :
    N.X n ⟶ ModuleCat.of R (Module.Dual R (M.X (-n))) :=
  ExactPairing.toModuleDualOfEvaluation (degreewiseNegEvaluation p n)

end CategoryTheory.CochainComplex.Duality
