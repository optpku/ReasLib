/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.IsoOverOpen.PuncturedStalk.FiniteFamily

/-!
# Scheme fibers and base change to punctured stalks

This module re-exports scheme-theoretic fibers, formed by pullback along the spectrum of a
point's residue field. It also gathers the finite-family setup for changing base to the
punctured stalks at closed points for morphisms of finite presentation that are isomorphisms
over an open subscheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FinitePresentationIsoOverOpen.puncturedStalkBaseChange

end AlgebraicGeometry.FinitePresentationIsoOverOpen.puncturedStalkBaseChange
