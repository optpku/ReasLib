/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Complex
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-Injectivity and Flat Direct Image

For a flat morphism of ringed sites, module pullback is exact.  Its right adjoint, module direct
image, therefore preserves K-injective cochain complexes.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v w z

namespace RingedSite.Hom.modulePushforwardComplex

end RingedSite.Hom.modulePushforwardComplex
