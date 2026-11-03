/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Sections
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Presentation

/-!
# Universal property of symmetric projective bundles

The pullback of the concrete tautological quotient defines the map from lifts
to invertible-quotient classes.  Representability is expressed as bijectivity
of this forward map, without storing an inverse or equivalence as input data.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle

variable {X P : Scheme.{u}} {ℰ : X.Modules} [ℰ.IsQuasicoherent]

namespace QuotientFunctor

end QuotientFunctor

namespace SymmetricPresentation

end SymmetricPresentation

end AlgebraicGeometry.Scheme.ProjectiveBundle
