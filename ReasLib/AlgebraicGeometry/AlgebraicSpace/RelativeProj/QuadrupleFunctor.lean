/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OpenOver
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Logic.Equiv.Sum
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Quadruple

/-!
# Size-safe relative projective functors of algebraic spaces

Quasi-compactness of an open subscheme supplies compactness for the corresponding
object of the slice when working with relative projective quadruples.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

/-- Quasi-compactness of an open of `T` is quasi-compactness of `openOver T V`. -/
instance openOver.instCompactSpace {S : Scheme.{u}} {T : Over S}
    (V : T.left.Opens) [CompactSpace V.toScheme] :
    CompactSpace (Scheme.openOver T V).left :=
  inferInstanceAs (CompactSpace V.toScheme)

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
