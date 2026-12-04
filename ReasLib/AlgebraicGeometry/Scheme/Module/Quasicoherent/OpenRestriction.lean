/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Equivalence

/-!
# Tools for restricting quasi-coherent modules to opens

This module re-exports the quasi-coherent pullback setting and the support
of a module sheaf, defined by its nonzero stalks. It also exposes the
categorical machinery for Serre quotients and their exact quotient
functors, alongside quasi-compact morphisms and equivalences.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh.OpenRestriction

end AlgebraicGeometry.Scheme.QCoh.OpenRestriction
