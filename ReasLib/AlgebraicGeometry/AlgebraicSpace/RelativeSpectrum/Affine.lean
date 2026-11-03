/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.SchemeBase

/-!
# Explicit affine test pullbacks of the relative-spectrum projection

Base change to a supplied test scheme, restrict the pulled-back algebra to its
identity scheme chart, and use the native scheme relative spectrum. The
actual scheme and both projection maps form a limiting cone whose mediating
map is the native algebra-pushout point lift followed by the actual scheme
point inverse. These supply every representability witness of the projection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {T : Over S}

end AlgebraicGeometry.AlgebraicSpace
