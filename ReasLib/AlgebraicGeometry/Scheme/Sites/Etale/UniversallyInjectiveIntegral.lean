/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AlmostCocontinuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.IntegralPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Reflection
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.CategoryTheory.Adjunction.EpiMono
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous.Colimits
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# Étale site context for universally injective integral morphisms

This module collects the small-to-big étale site comparison and the site-theoretic
tools for almost cocontinuity, reflection, and direct image. It also re-exports
universally injective morphisms and the categorical tools for epimorphisms,
monomorphisms, and preservation of finite connected limits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open scoped MorphismOfTopoiIn

noncomputable section

universe u w

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [UniversallyInjective f] [IsIntegralHom f]

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

end AlgebraicGeometry.Scheme.Etale.SmallToBig

namespace AlgebraicGeometry.SmallEtale

end AlgebraicGeometry.SmallEtale
