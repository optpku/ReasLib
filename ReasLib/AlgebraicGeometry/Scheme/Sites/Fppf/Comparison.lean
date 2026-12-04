/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.FinitePresentation
public import Mathlib.AlgebraicGeometry.Sites.Fpqc


/-!
# Imports for fppf site comparisons

This module re-exports the fppf and fpqc topologies, the syntomic comparison
imports, and the flatness and finite-presentation results for syntomic morphisms.
It also provides the standard-cover criteria for sheaf extensions and the
categorical machinery for morphisms of sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.StandardTopology

end AlgebraicGeometry.StandardTopology
