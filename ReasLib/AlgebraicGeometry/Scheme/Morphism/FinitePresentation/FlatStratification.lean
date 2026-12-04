/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.GenericFlatness.Stratification

/-!
# Flatness and stratifications

This module re-exports the theory of flat morphisms and the setup for generic flatness
stratifications of finitely presented modules. The stratifications use ideal sheaves to
describe successive locally closed subschemes on which the restricted module is flat.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.FinitePresentation

end AlgebraicGeometry.Scheme.Hom.FinitePresentation
