/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Valuative realization of specializations on schemes
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace _root_.Specializes

/-- A valuative realization of two points in a scheme carries a chosen map from the residue field
of the general point to its prescribed field. The specialization proof is deliberately not part
of the data. -/
@[stacks 01J8 "valuative realization of a specialization"]
structure ValuationRealization {S : Scheme.{u}} (s' s : S) {K : Type u} [Field K]
    (i : S.residueField s' ⟶ CommRingCat.of K) where
  /-- The valuation subring realizing the two points. -/
  V : ValuationSubring K
  /-- The morphism from the spectrum of the realizing valuation subring. -/
  hom : Spec (CommRingCat.of V) ⟶ S
  /-- Compatibility with the chosen residue-field map at the general point. -/
  genericSq :
    CommSq (Spec.map i)
      (Spec.map (CommRingCat.ofHom (algebraMap V K)))
      (S.fromSpecResidueField s') hom
  /-- The closed point maps to the prescribed special point. -/
  map_closedPoint : hom (IsLocalRing.closedPoint V) = s

namespace ValuationRealization

/-- Read the chosen residue-field map of a valuative realization. -/
@[stacks 01J8 "valuative realization residue-field map"]
abbrev residueFieldMap {S : Scheme.{u}} {s' s : S} {K : Type u} [Field K]
    {i : S.residueField s' ⟶ CommRingCat.of K}
    (_ : ValuationRealization s' s i) : S.residueField s' ⟶ CommRingCat.of K := i

/-- Transport a valuative realization across an equality of its prescribed residue-field maps. -/
@[stacks 01J8 "valuative realization map-index transport"]
def cast {S : Scheme.{u}} {s' s : S} {K : Type u} [Field K]
    {i j : S.residueField s' ⟶ CommRingCat.of K} (h : i = j)
    (D : ValuationRealization s' s i) : ValuationRealization s' s j :=
  h ▸ D

attribute [stacks 01J8 "valuative realization subring"] ValuationRealization.V
attribute [stacks 01J8 "valuative realization scheme morphism"] ValuationRealization.hom
attribute [stacks 01J8 "valuative realization generic square"] ValuationRealization.genericSq
attribute [stacks 01J8 "valuative realization closed-point equation"]
  ValuationRealization.map_closedPoint

/-- The canonical map from the spectrum of the prescribed field to the ambient scheme. -/
@[stacks 01J8 "generic map of a valuative realization"]
noncomputable def genericMap {S : Scheme.{u}} {s' s : S} {K : Type u} [Field K]
    {i : S.residueField s' ⟶ CommRingCat.of K} (D : ValuationRealization s' s i) :
    Spec (CommRingCat.of K) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap D.V K)) ≫ D.hom

end ValuationRealization

end _root_.Specializes
