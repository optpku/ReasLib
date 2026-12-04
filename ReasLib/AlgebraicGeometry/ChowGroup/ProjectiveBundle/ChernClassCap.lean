/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula
public import ReasLib.AlgebraicGeometry.ChowGroup.Reindex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Imports for Chern class cap products on projective bundles

This module re-exports the projective-bundle formula, including flat pullback to the bundle
and cap product with the first Chern class of the tautological module. It also exposes
reindexing of Chow classes along equalities of degrees.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.ProjectiveBundle

end AlgebraicGeometry.ChowGroup.ProjectiveBundle
