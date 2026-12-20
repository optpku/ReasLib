/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtale
public import ReasLib.CategoryTheory.Sites.SpecialCocontinuous

/-!
# Comparison of affine ind-étale and small pro-étale sites

The inclusion of affine ind-étale objects of the small pro-étale site of an
affine scheme is special cocontinuous. Restriction of type-valued sheaves
along this inclusion is therefore an equivalence.
-/

@[expose] public section

open CategoryTheory
open Opposite
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.ProEt.AffineIndEtaleComparison

private instance inclusionHasPointwiseRightKanExtension (S : Scheme.{u}) [IsAffine S]
    (A : Type (u + 2)) [Category.{u + 1} A]
    [CategoryTheory.Limits.HasLimitsOfSize.{u, u + 1} A] :
    ∀ F : (AffineIndEtale S)ᵒᵖ ⥤ A,
      (affineIndEtaleInclusion S).op.HasPointwiseRightKanExtension F :=
  fun F Y => (inferInstance : CategoryTheory.Limits.HasLimit
    (StructuredArrow.proj Y (affineIndEtaleInclusion S).op ⋙ F))

end AlgebraicGeometry.Scheme.ProEt.AffineIndEtaleComparison

namespace AlgebraicGeometry.Scheme.ProEt

end AlgebraicGeometry.Scheme.ProEt

namespace AlgebraicGeometry.Scheme.ProEt.AffineIndEtaleComparison

end AlgebraicGeometry.Scheme.ProEt.AffineIndEtaleComparison
