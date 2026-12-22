/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import Mathlib.Data.Fintype.Shrink
public import ReasLib.CategoryTheory.Galois.Equivalence
public import ReasLib.CategoryTheory.Galois.Functoriality
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# Upper tails of inverse systems of schemes

For a preorder `I` and a starting index `i₀`, `connectedTail` consists of the
indices `i` with `i₀ ≤ i`. For a diagram of schemes indexed by the order dual
of `I`, `connectedTailSchemeHom` reads off the transition morphism from an
arrow in the order dual of that tail. These definitions give an indexing
setup for studying étale fundamental groups along inverse systems.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Functor
open AlgebraicGeometry
open scoped FintypeCatDiscrete

universe u

namespace AlgebraicGeometry.Scheme

/-- The upper tail of a preordered index set starting at a specified index. -/
abbrev connectedTail (I : Type u) [Preorder I] (i₀ : I) :=
  { i : I // i₀ ≤ i }

/-- The scheme transition morphism induced by an arrow between indices in an upper tail. -/
def connectedTailSchemeHom {I : Type u} [Preorder I] (D : OrderDual I ⥤ Scheme.{u})
    {i₀ : I} {i j : OrderDual (connectedTail I i₀)} (arrow : i ⟶ j) :
    D.obj (OrderDual.toDual i.1) ⟶ D.obj (OrderDual.toDual j.1) :=
  D.map (homOfLE (leOfHom arrow))

end AlgebraicGeometry.Scheme
