/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic.Existence
public import ReasLib.RingTheory.Completion.LocalRing
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Existence of dualizing complexes

This module collects the two formulations of dualizing complexes, intrinsic and relative
to a chosen closed monoidal structure. It also re-exports the algebraic setup for
existence questions over Dedekind domains and local rings complete in the topology
of their maximal ideal.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
