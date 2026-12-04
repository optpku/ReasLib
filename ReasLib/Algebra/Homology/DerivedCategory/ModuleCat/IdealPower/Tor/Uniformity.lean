/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Tor
public import ReasLib.Algebra.Category.ModuleCat.ProjectiveResolution.Uniformity

/-!
# Ideal-power Tor towers and projective resolutions

This module re-exports the inverse system with stages `Tor_p^A(M, A / I^(n+1))`
and the homological tools for studying Tor via projective resolutions. These tools
include the Ext classes associated to images of resolution differentials and
derived-category criteria for pseudo-coherence.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower

open Abelian

end CategoryTheory.DerivedCategory.IdealPower
