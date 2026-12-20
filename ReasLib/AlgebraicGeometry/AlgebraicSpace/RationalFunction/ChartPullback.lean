/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction

/-! 
# Rational functions on a supplied étale scheme chart

The open domain of a partial map already carries relative representability data. Pulling
that domain back to a supplied scheme chart gives a scheme and an actual open immersion.
Its native open-image isomorphism turns the coordinate function into a section on a dense
open of the chart, hence into a scheme rational function.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RationalFunctionChart

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable (f : PartialMap X (affineLine S)) (T : Over S) (p : ofOver T ⟶ X)

/-- The scheme representing the actual pullback of the domain to the given chart. -/
def domainOver : Over S := f.domain.prop.presheaf.1.pullback p

/-- The represented pullback's actual morphism to the chart. -/
def domainInclusion : domainOver f T p ⟶ T := f.domain.prop.presheaf.1.snd p

/-- The projection from the pulled-back open domain to the chart is an open immersion. -/
def domainInclusion_isOpenImmersion :
    AlgebraicGeometry.IsOpenImmersion (domainInclusion f T p).left :=
  f.domain.prop.presheaf.property_snd p

/-- The represented pullback square supplied by the input open-domain data. -/
theorem domain_isPullback :
    IsPullback (f.domain.prop.presheaf.1.fst p) (yoneda.map (domainInclusion f T p))
      f.domain.hom p :=
  f.domain.prop.presheaf.1.isPullback p

/-- The actual map to the affine line on the represented domain, extracted by native Yoneda. -/
def domainCoordinateMap : domainOver f T p ⟶ affineLineOver S :=
  yonedaEquiv (f.domain.prop.presheaf.1.fst p ≫ f.hom)

/-- The actual coordinate section on the represented scheme domain. -/
def domainSection : Γ((domainOver f T p).left, ⊤) :=
  coordHom (domainCoordinateMap f T p)

/-- The actual image open inside the supplied scheme chart. -/
def domainOpen : T.left.Opens :=
  @Scheme.Hom.opensRange _ _ (domainInclusion f T p).left
    (domainInclusion_isOpenImmersion f T p)

/-- Transport the actual section to the image open using the native open-immersion inverse. -/
def openSection : Γ(T.left, domainOpen f T p) :=
  (domainOpen f T p).topIso.hom
    ((@Scheme.Hom.isoOpensRange _ _ (domainInclusion f T p).left
      (domainInclusion_isOpenImmersion f T p)).inv.appTop (domainSection f T p))

end AlgebraicGeometry.AlgebraicSpace.RationalFunctionChart
