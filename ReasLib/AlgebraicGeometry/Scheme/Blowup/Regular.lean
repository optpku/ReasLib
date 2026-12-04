/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Regularity of blowups

This module re-exports blowups, regular schemes, and the correspondence
between ideals of a ring and ideal sheaves on its spectrum. This allows
one to formulate regularity questions for blowups of affine schemes with
centers specified by ring ideals.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
