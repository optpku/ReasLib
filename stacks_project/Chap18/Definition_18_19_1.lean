/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Ambient
import StacksCheckRecall

/-!
# Definition 18.19.1

Compatibility facade for localization of a ringed site at an object. The localized ringed site is
owned by `ReasLib.AlgebraicGeometry.RingedSite.Localization`; its three module functors are owned
by `ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w z

namespace RingedSite

/- Definition 18.19.1 (1): the localization at `U` is the ringed slice site with the exact
universe level forced by `Over U`. -/

/- Definition 18.19.1 (1): the carrier of the localized ringed site is `C / U`. -/

/- Definition 18.19.1 (1): its topology is the slice topology. -/

/- Definition 18.19.1 (1): its structure sheaf is the restriction of `𝒪` to the slice. -/

/- Definition 18.19.1 (2): the localization morphism is presented on sites by the forgetful
functor `X / U ⥤ X`. -/

section ToposMorphism

variable [UnivLE.{max u v, w}]

/- Definition 18.19.1 (2): localization is the canonical morphism from the localized ringed
topos to the ambient one. -/

/- Definition 18.19.1 (2): its direct-image structure map is adjoint to the identity
`j_U⁻¹ 𝒪 = 𝒪_U`. -/

end ToposMorphism

/- The module restriction owner uses the same structure-ring map in direct-image form. -/

/- Definition 18.19.1 (4): restriction sends `𝒪`-modules on `C` to `𝒪.over U`-modules on
`C / U`. -/

/- Definition 18.19.1 (4): restriction obeys the objectwise rule
`(F|_U)(V ⟶ U) = F(V)`. -/

section LowerShriek

/- Definition 18.19.1 (5): extension by zero is the left adjoint of restriction. Its existence
and exactness are supplied by the subsequent lemmas. -/

end LowerShriek

section DirectImage

/- Definition 18.19.1 (3): direct image sends modules on the localized ringed site back to
modules on the original ringed site. -/

/- The restriction/direct-image adjunction records the canonical role of `j_{U*}`. -/

end DirectImage

end RingedSite
