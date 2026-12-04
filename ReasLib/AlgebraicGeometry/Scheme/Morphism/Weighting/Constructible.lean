/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Weighting

/-!
# Constructible sets and weightings of scheme morphisms

This module re-exports constructible sets, which are generated from
retrocompact open sets by finite Boolean operations, and the finite
presentation condition for scheme morphisms. It also exposes integer-valued
weightings of locally quasi-finite morphisms, defined by local constancy of
fiber integrals on finite open restrictions after étale base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
