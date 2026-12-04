/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.AffineComparison.Derived
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Tactic.CrossRefAttribute

/-!
# The naive cotangent complex in the étale setting

This module collects the affine polynomial comparison for the naive cotangent complex and
the derived category of scheme modules. It also exports the theory of étale morphisms of
schemes for use with those constructions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

end AlgebraicGeometry.Scheme.Hom.NaiveCotangent
