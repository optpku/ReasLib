/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalAcyclicity
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Torsion
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Basic
public import ReasLib.CategoryTheory.Sites.Sheafification.Abelian

/-!
# Coefficients for étale local acyclicity

This module re-exports constant `ℤ/nℤ` sheaves, the placement of abelian
étale sheaves in derived degree zero, and the stalkwise torsion condition
with orders invertible on a base scheme. It also re-exports locally constant
sheaves and their models on slice sites, together with weak sheafification
for abelian-group-valued presheaves.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

open EtaleVanishingCycles

end AlgebraicGeometry.Scheme
