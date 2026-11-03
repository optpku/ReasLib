/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Ideal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Rees
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Twist

/-!
# Blowups of algebraic spaces in quasi-coherent ideal sheaves

A chosen blowup of an algebraic space `X` in a quasi-coherent ideal sheaf `I`
is a relative projective spectrum of the Rees algebra of `I`. The center is the
closed subspace cut out by `I`, and the exceptional divisor is the inverse image
of that center.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open RelativeProj

namespace Blowup

end Blowup

end AlgebraicGeometry.AlgebraicSpace
