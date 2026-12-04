/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.VectorBundleLocus
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.FlatCoefficients

/-!
# Vector-bundle loci and perfect pushforward

This module re-exports scheme base change for modules and open families,
the vector-bundle locus interface for perfect derived modules, and the
perfect pushforward interface for flat coefficients. The vector-bundle
locus is described using fiber Betti numbers concentrated in a single
degree with the prescribed rank.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
