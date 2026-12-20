/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Locality.Criteria
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import ReasLib.AlgebraicGeometry.AffineScheme.StandardMorphisms
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AffineDescent
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFpqc
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSmooth
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSyntomic.Basic
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic
public import Mathlib.Data.List.TFAE

/-!
# Pointwise finite type of morphisms of algebraic spaces

A morphism of algebraic spaces is of finite type at a point when it is
locally of finite type after restriction to an open subspace neighbourhood,
and its local finite type property admits equivalent pointwise, base-change,
étale-square, and Zariski-cover characterizations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace LocallyOfFiniteType

/-- Every base change of `f` along a morphism from a scheme is locally of
finite type.
Stacks, Tag 040Y (3), `tex/spaces-morphisms.tex:4405–4406`. -/
abbrev baseChangeOnSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  Locality.Criteria.forallScheme (@LocallyOfFiniteType S) f

/-- Every base change of `f` along a morphism from an affine scheme is locally
of finite type.
Stacks, Tag 040Y (4), `tex/spaces-morphisms.tex:4407–4408`. -/
abbrev baseChangeOnAffineSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  Locality.Criteria.forallAffine (@LocallyOfFiniteType S) f

/-- Every étale scheme square over `f` has locally-of-finite-type top arrow.
Stacks, Tag 040Y (7), `tex/spaces-morphisms.tex:4414–4422`. -/
abbrev forallEtaleSquare {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  Locality.Criteria.forallEtaleSquare (@AlgebraicGeometry.LocallyOfFiniteType) f

end LocallyOfFiniteType

namespace LocallyOfFiniteType

end LocallyOfFiniteType

end AlgebraicGeometry.AlgebraicSpace
