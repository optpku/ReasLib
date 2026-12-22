/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Topology.Sets.Opens
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.LowerShriek

/-! # Mayer–Vietoris comparison maps and exactness for module sheaves -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

/-- The structure morphism `U ×_X V ⟶ X`, as `Limits.pullback.fst j f ≫ j`. -/
abbrev fiberHom {U V X : AlgebraicSpace S} (j : U ⟶ X) (f : V ⟶ X) :
    Limits.pullback j f ⟶ X :=
  Limits.pullback.fst j f ≫ j

/-- The two structure maps of `U ×_X V` agree as morphisms to `X`. -/
def fiberHom_eq {U V X : AlgebraicSpace S} (j : U ⟶ X) (f : V ⟶ X) :
    fiberHom j f = Limits.pullback.snd j f ≫ f :=
  Limits.pullback.condition

end AlgebraicGeometry.AlgebraicSpace.Modules
