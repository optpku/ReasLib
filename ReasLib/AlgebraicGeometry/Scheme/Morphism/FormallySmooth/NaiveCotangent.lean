/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Homology
public import ReasLib.AlgebraicGeometry.Scheme.Module.LocallyProjective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallySmooth.Locality
public import ReasLib.RingTheory.Smooth.FormallySmooth.Criteria
import Mathlib.Tactic.CrossRefAttribute

/-!
# Formal smoothness and the naive cotangent complex

This module re-exports homology of the naive cotangent complex and locally projective
scheme modules, whose sections over every affine open are projective. The other
exports concern locality of formal smoothness for schemes and criteria for formal
smoothness of algebras.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FormallySmooth

end AlgebraicGeometry.FormallySmooth
