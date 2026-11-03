/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FiniteProjective
public import ReasLib.AlgebraicGeometry.FormalDeformation.FiniteProjective.Deformation
import StacksCheckRecall

/-!
# Finite projective modules as a category cofibered in groupoids
-/

@[expose] public section

open CategoryTheory

universe u

/- Example 93.4.1 (Finite projective modules) (1): the category `F` of pairs `(A, M)` with
`M` a finite projective `A`-module, with morphisms `(f, g) : (B, N) ⟶ (A, M)` given by
`f : B ⟶ A` in `C_Λ` together with an `f`-linear map inducing `N ⊗_{B, f} A ≅ M`,
and with projection `p : F ⥤ C_Λ` cofibered in groupoids. -/

/- Example 93.4.1 (Finite projective modules) (2): given a finite-dimensional `k`-vector
space `V`, the object `x₀ = (k, V)` of `F(k)` and the slice `Def_V = F_{x₀}`. -/

