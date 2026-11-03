/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage

/-!
# Comparison of `f`-maps with small étale pushforward

An `f`-map of sheaves of sets is determined by, and determines, a morphism into the small étale
pushforward, by evaluating the right Kan extension of `ℱ` at the fibre product `X ×_Y V`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}

variable {𝒢 : Sheaf (smallEtaleTopology Y) (Type (u + 1))}
variable {ℱ : Sheaf (smallEtaleTopology X) (Type (u + 1))}

namespace FMap

end FMap

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable (𝒢 : Sheaf (smallEtaleTopology Y) (Type (u + 1)))
variable (ℱ : Sheaf (smallEtaleTopology X) (Type (u + 1)))

end AlgebraicGeometry.AlgebraicSpace

