/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction

/-!
# Derived global sections and change of scalars

This module re-exports the comparison between derived global sections and derived direct image
for sheaves of modules on ringed sites, together with the derived pullback-pushforward
adjunction. It also re-exports the adjunction between derived extension and restriction of
scalars along a homomorphism of commutative rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite RingedSite.Hom

universe u

namespace RingedSite.Hom

end RingedSite.Hom
