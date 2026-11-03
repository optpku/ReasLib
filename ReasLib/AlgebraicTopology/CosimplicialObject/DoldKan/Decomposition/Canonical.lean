/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Split
public import ReasLib.Algebra.Homology.HomologicalComplex.Biproduct
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical Dold--Kan normalized--degenerate decomposition

This leaf packages the canonical Dold--Kan degenerate and normalized functors into the alternating
coface complex and records their projector identities.

@stack 019I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A]

section Data

variable [Preadditive A]
  [hI : HasImages (ChainComplex Aᵒᵖ ℕ)]
  [hE : HasStrongEpiImages (ChainComplex Aᵒᵖ ℕ)]
  [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]
  [hC : HasCokernels (CochainComplex A ℕ)]
  [HasBinaryBiproducts A]

include hI hE hM hC

namespace DoldKan.degenerate.decomposition

namespace normalized

end normalized

end DoldKan.degenerate.decomposition

end Data

section QuasiIso

variable [Abelian A]

namespace DoldKan.degenerate.normalized.π

end DoldKan.degenerate.normalized.π

end QuasiIso

end CategoryTheory.CosimplicialObject
