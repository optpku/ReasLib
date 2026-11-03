/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Existence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.QCoh.DerivedDescent

/-! # Quasi-coherent unbounded descent for an fppf hypercovering -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open Functor
open scoped Simplicial

universe u

/- Lemma 85.34.4 (1): For an fppf hypercovering augmentation, quasi-coherent modules
on the total étale ringed topos form a weak Serre subcategory of all native module sheaves. -/

/- Lemma 85.34.4 (2): Exact inverse image for the Section 85.32 total augmentation
is an equivalence on unbounded derived categories with quasi-coherent homology.
Its right adjoint is the canonical unbounded derived direct image Ra_* below. -/

