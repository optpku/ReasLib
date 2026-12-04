/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.RingTheory.AbsolutelyIntegrallyClosed

/-!
# Étale cohomology and absolutely integrally closed rings

This module re-exports affine schemes, the small étale site, constant sheaves,
and sheaf cohomology. It also exports the ring property that every monic
polynomial splits, for use with spectra of absolutely integrally closed rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
