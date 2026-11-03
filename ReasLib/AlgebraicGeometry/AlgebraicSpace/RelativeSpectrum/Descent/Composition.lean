/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Descent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.ChartCartesian

/-!
# Concrete composition in the relative-spectrum descent relation

The triple-overlap scheme is the actual pullback of the base atlas relation.
Chart-spectrum pullback lifts provide the limiting cone of its spectrum, and
the represented kernel-pair lift supplies the composition map.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The actual triple overlap U×_XU×_XU, formed by composing the base relation arrows. -/
abbrev relativeSpectrumTripleOver (X : AlgebraicSpace S) : Over S :=
  pullback (atlasKernelPair_s X) (atlasKernelPair_t X)

end AlgebraicGeometry.AlgebraicSpace
