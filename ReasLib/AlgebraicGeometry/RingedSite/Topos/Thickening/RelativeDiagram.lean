/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Cube
import Mathlib.Tactic.DSimpPercent

/-!
# Diagrams of thickenings of ringed topoi

This module re-exports the short exact sequences of structure sheaves associated
to thickenings and the comparison maps for the inverse-image modules in a
commutative square of thickenings. It also re-exports open cubes of morphisms
of ringed topoi with invertible 2-cells on the left and lower faces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uC2 vC2 uC2p vC2p uB2 vB2 uB2p vB2p uC1 vC1 uC1p vC1p uB1 vB1 uB1p vB1p w

namespace RingedSite.ToposHom.Thickening

namespace RelativeDiagram

variable {Q}

end RelativeDiagram

end RingedSite.ToposHom.Thickening
