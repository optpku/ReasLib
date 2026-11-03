/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.RelativeComparison

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.DeRham.Kunneth

noncomputable section

universe u

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

variable [Smooth a] [Smooth b] [QuasiCompact a] [QuasiCompact b]
variable [IsAffineHom (pullback.diagonal a)] [IsAffineHom (pullback.diagonal b)]

/- Lemma 50.8.3: for smooth quasi-compact morphisms with affine relative diagonals, the
canonical relative de Rham cup-product comparison is an isomorphism in `D(𝒪_S)`. -/

