/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Beilinson.Generation.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation.QuasiAffine

@[expose] public section

open CategoryTheory

universe u

section

variable {X Y : AlgebraicGeometry.Scheme.{u}}
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable (f : X ⟶ Y)

/- Remark 36.16.4 (1): for a morphism of quasi-compact and quasi-separated schemes,
derived pushforward reflects zero objects exactly when it reflects isomorphisms. -/

/- Remark 36.16.4 (2): for a weak generator on the target, derived pushforward reflects zero
objects exactly when its derived pullback is a weak generator. -/

end

section

variable {X Y : AlgebraicGeometry.Scheme.{u}}
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable (f : X ⟶ Y) [AlgebraicGeometry.IsAffineHom f]

/- Remark 36.16.4 (3): derived pushforward along an affine morphism reflects isomorphisms. -/

end

section

variable {X Y : AlgebraicGeometry.Scheme.{u}}
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable (f : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion f]

/- Remark 36.16.4 (4): derived pushforward along a quasi-compact open immersion reflects
isomorphisms. -/

end

section

variable {X Y Z : AlgebraicGeometry.Scheme.{u}}
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable [CompactSpace Z] [QuasiSeparatedSpace Z]
variable (f : X ⟶ Y) (g : Y ⟶ Z)

/- Remark 36.16.4 (5): conservativity of derived pushforward is stable under composition. -/

end

/- Remark 36.16.4 (6): the degree-zero structure sheaf weakly generates the derived category
with quasicoherent cohomology on a quasi-affine scheme. -/

section

variable (A : Type u) [CommRing A] (n : ℕ) {X : AlgebraicGeometry.Scheme.{u}}
variable (i : X ⟶ AlgebraicGeometry.ProjectiveSpace.scheme A n)
variable [AlgebraicGeometry.QuasiCompact i] [AlgebraicGeometry.IsImmersion i]

/- Remark 36.16.4 (7): the pullback of the derived Beilinson generator to a quasi-compact
locally closed subscheme of projective space is a weak generator. -/

end
