/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Composition.Canonical
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Monoidal
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProduct
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Functor.Derived.TensorComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.ExternalProduct

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeCupProduct

open Modules.Kunneth

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

-- Local declaration justification (metaprogramming implementation): expose this private
-- abbreviation's canonical body to the exported coefficient comparison under Lean's module system.

-- Local declaration justification (metaprogramming implementation): expose this private
-- abbreviation's canonical body to the exported coefficient comparison under Lean's module system.

-- Local declaration justification (metaprogramming implementation): the exported construction
-- uses a private abbreviation for the same canonical comparison, without adding a public map API.

-- Local declaration justification (metaprogramming implementation): the exported construction
-- uses a private abbreviation for the same canonical comparison, without adding a public map API.

section

-- Local declaration justification (metaprogramming implementation): retain access to the
-- private canonical-comparison abbreviations in the exported construction's inherited hypotheses.

-- Local declaration justification (metaprogramming implementation): retain access to the
-- private canonical-comparison abbreviations in the exported construction's inherited hypotheses.

end

end AlgebraicGeometry.Scheme.RelativeCupProduct

end
