/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.FormalSpectrum.Colimit
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.RingTheory.Topology.Adic.Complete

/-!
# The category fibred in groupoids associated to Spf(A)

The fppf functor `X = Spf(A)` determines a category fibred in sets by the discrete
Grothendieck construction, and we forget from sets to
groupoids so that `QC` applies.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory FiberedCategoryOver
open AlgebraicGeometry.AffineFormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
