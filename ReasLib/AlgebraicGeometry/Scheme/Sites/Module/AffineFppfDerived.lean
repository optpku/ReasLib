/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineFppf
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain

/-!
# Derived global sections on the affine fppf site

This module re-exports abelian sheaves on the big affine fppf site of a spectrum
and global sections, given by evaluation at the identity object. It also exposes
the construction that associates a total right derived functor to an additive
functor on cochain complexes when the requisite localization property is available.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineFppf

variable (A : CommRingCat.{u})
variable [HasSheafify (bigAffineFppfTopology (Spec A)) AddCommGrpCat.{u}]

variable [HasDerivedCategory (AbelianSheaf A)] [HasDerivedCategory AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.AffineFppf
