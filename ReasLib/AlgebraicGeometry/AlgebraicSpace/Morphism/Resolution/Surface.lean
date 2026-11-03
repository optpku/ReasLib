/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RegularAt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Alteration
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Resolution
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.NormalizedSequence

/-!
# Lipman's criterion for algebraic surfaces

For a two-dimensional integral Noetherian algebraic space, existence of a regular
alteration is equivalent to existence of a resolution of singularities, to a
resolution by normalized blowups, and to finiteness of the normalization together
with finitely many non-regular points whose henselian local rings have normal
adic completions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace IsLocalRing

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (Y : AlgebraicSpace S)  

end AlgebraicGeometry.AlgebraicSpace
