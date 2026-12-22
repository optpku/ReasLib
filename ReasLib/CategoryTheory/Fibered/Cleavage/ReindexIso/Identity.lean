/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Composition
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity comparisons for cleavage reindexing

This leaf owns the canonical identity comparison, its objectwise calculation rules, and the
section criterion for faithful reindexing.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

variable {p : S ⥤ C} (χ : p.Cleavage)

/-- The ambient-domain comparison underlying the identity reindexing component.

It is the canonical `DomainIso.ofBaseIso` comparison between the chosen lift over `𝟙 U` and the
identity lift, with the base isomorphism specialized to `Iso.refl U`. -/
noncomputable abbrev Reindex.idAmbientIso
    (U : C) (x : Fiber p U) :
    x.1 ≅ ((𝟙 U)⁎[χ] x).1 :=
  IsStronglyCartesian.DomainIso.ofBaseIso (g := Iso.refl U) p
    (Category.id_comp (𝟙 U)).symm
    (χ.cartesianHom (𝟙 U) x) (𝟙 (x.1))
    (cartesianHom.isStronglyCartesian χ (𝟙 U) x)
    (Functor.IsHomLift.isStronglyCartesian_of_isIso
      (p := p) (f := 𝟙 U) (φ := 𝟙 (x.1)) (𝟙 x : x ⟶ x).2)

/- Proof strategy: unfold `Reindex.idIsoApp` and apply `IsCartesian.fac` to the
domain-uniqueness isomorphism between the identity and chosen cartesian arrows. -/

/- Proof strategy: insert `Reindex.idIsoApp.hom.fac` and cancel the inverse-hom pair of
`Reindex.idIsoApp`. -/

/- Proof strategy: forget to `S`, postcompose with the chosen cartesian arrow over `𝟙 U`,
and use `reindexMap.fac` plus `Reindex.idIsoApp.hom.fac`; cartesian uniqueness finishes. -/

/- Proof strategy: ext objectwise and apply cartesian uniqueness after forgetting to `S`;
`hα` and `Reindex.idIsoApp.hom.fac` give the same postcomposition. -/

end Functor.Cleavage

end CategoryTheory
