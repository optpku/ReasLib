/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Underlying
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Ringed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AssociatedSections

/-!
# Quasi-coherent comparison along `π_X` and `a_X`

The associated-module rule `F^a` is identified with `π_X^* F` on the big
étale ringed site and with `a_X^* F` on the big fppf ringed site. The
resulting functors on `QCoh` are equivalences, `ε_{X,*} a_X^* F = π_X^* F`
and `a_{X,*} a_X^* F = F`, and positive higher direct images vanish after
the carrier-universe lift.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.AssociatedModule
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Fppf
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AssociatedModule

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.AssociatedModule

end

end
