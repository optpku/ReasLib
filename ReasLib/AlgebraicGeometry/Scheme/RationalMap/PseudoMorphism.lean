/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Reduced

/-!
# Pseudo-partial maps of schemes

A pseudo-partial map is a morphism defined on a scheme-theoretically dense open
subscheme of its source. It can be restricted to a smaller scheme-theoretically
dense open. Two pseudo-partial maps agree if their restrictions to a common
scheme-theoretically dense open coincide.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- A pseudo-partial map is a morphism defined on a scheme-theoretically dense open
subscheme of its source. -/
structure PseudoPartialMap (X Y : Scheme.{u}) where
  /-- The open domain on which the pseudo-partial map is defined. -/
  domain : X.Opens
  /-- The domain of a pseudo-partial map is scheme-theoretically dense. -/
  schemeTheoreticallyDense_domain : schemeTheoreticallyDense domain
  /-- The morphism defined on the open domain. -/
  hom : domain.toScheme ⟶ Y

namespace PseudoPartialMap

/-- Restrict a pseudo-partial map to a scheme-theoretically dense open subdomain. -/
def restrict {X Y : Scheme.{u}} (f : PseudoPartialMap X Y) (U : X.Opens)
    (hU : schemeTheoreticallyDense U) (hU' : U ≤ f.domain) : PseudoPartialMap X Y where
  domain := U
  schemeTheoreticallyDense_domain := hU
  hom := X.homOfLE hU' ≫ f.hom

/-- Two pseudo-partial maps agree when their morphisms coincide on a common
scheme-theoretically dense open subdomain. -/
protected def equiv {X Y : Scheme.{u}} (f g : PseudoPartialMap X Y) : Prop :=
  ∃ W : X.Opens, schemeTheoreticallyDense W ∧
    ∃ (hWl : W ≤ f.domain) (hWr : W ≤ g.domain),
      X.homOfLE hWl ≫ f.hom = X.homOfLE hWr ≫ g.hom

end PseudoPartialMap

namespace PseudoPartialMap

end PseudoPartialMap

namespace PseudoMorphism

end PseudoMorphism

namespace PseudoPartialMap

end PseudoPartialMap

namespace PseudoMorphism

end PseudoMorphism

end AlgebraicGeometry.Scheme
