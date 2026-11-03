/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion

/-!
# The conormal sequence of an immersion of algebraic spaces

For an immersion `i : Z ⟶ X` of algebraic spaces over `B`, the canonical
conormal map induced by `d_{X/B}` and the canonical comparison on relative
differentials form a right-exact sequence

  `C_{Z/X} ⟶ i^* Ω_{X/B} ⟶ Ω_{Z/B} ⟶ 0`.

`C_{Z/X}` is the coborder pullback of `I / I²` along `IsImmersion.liftCoborder i`.
The first arrow is induced on that closed immersion by `d_{U/B}`, then
transported to `i^* Ω_{X/B}` along the explicit étale-restriction inverse of
the open-immersion differentials comparison, `pullbackCompIso`, and `eqToIso` of
`liftCoborder_comp`. The second arrow is `Hom.Differentials.comparison` of the
identity square on `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open Sheaf.InternalModule
open PresheafOfModules.DifferentialsConstruction

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.Differentials

variable {S : Scheme.{u}} {B X Z : AlgebraicSpace S}
variable (i : Z ⟶ X) [IsImmersion i] (f : X ⟶ B)

end AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.Differentials
