/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Over
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.FiniteProjective
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.At
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical RHom models for derived internal Hom

Canonical derived enriched Hom is the root owner in this leaf.  Its object and universal map do
not depend on a chosen monoidal or closed structure on the derived category.  Projective-minus
computations are proposition-valued until a concrete inverse to that universal map is available;
no non-Prop isomorphism data is extracted from a deferred `IsIso` proof.

The optional closed bridge is separate.  It consumes an explicit ambient tensor model and an
explicit family of adjunctions identifying canonical `RHom(K, -)` as the right adjoint of canonical
fixed-right derived tensoring.  Only then is canonical `RHom` compared with the internal Hom
selected by an ordinary `MonoidalClosed` owner.

The generic enriched-Hom owner separates the universe of `A` from the carrier universe of
`ModuleCat A`.  This module facade is the standard same-universe convenience specialization
`ModuleCat.{v} A` (and its public `Has` abbreviation currently erases the carrier-universe
parameter); cross-universe consumers should use the carrier-polymorphic `RHom.At` facade (or the
generic `CochainComplex.Enriched.Over.RHom` owner).  No monoidal structure is needed here.

@stack 0E1U
-/

@[expose] public section

noncomputable section

universe r v

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom

variable {A : Type r} [CommRing A]

/- The curried and source-variable forms keep the contravariant input visible for downstream
  constructions that build towers of derived Hom objects. -/

/- The fixed-target form is the source-variable owner; it is intentionally separate from the
  target-variable `targetFunctor` so variance is never inferred from a coercion. -/

end CategoryTheory.DerivedCategory.InternalHom.RHom

namespace CochainComplex.ProjectiveMinus

open CategoryTheory

variable {A : Type r} [CommRing A]

end CochainComplex.ProjectiveMinus
