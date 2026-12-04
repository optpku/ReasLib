/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.GenericFlatness.Stratification

/-!
# Base change of scheme-theoretic images and flatness stratifications

This module re-exports the condition that formation of a scheme-theoretic
image commutes with arbitrary base change. It also re-exports the
generic-flatness material for stratifications by locally closed subschemes,
where flatness of modules is considered on each stratum.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
