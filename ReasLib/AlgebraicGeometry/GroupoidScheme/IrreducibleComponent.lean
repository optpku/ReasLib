/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.FieldTheory.IsAlgClosed.Cardinality
public import ReasLib.FieldTheory.Normal.Embeddings
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Field
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.RationalPoint
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Saturation
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.Scheme.Over.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Stabilizer
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Translation
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Closeds
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local

/-!
# Irreducible components of groupoid schemes over fields

This module selects the irreducible component through the identity arrow and records its
uniqueness and geometric irreducibility for both field structures induced by source and target.
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The irreducible component of the arrow scheme selected by the identity point. -/
def identityIrreducibleComponent {S : Scheme.{u}} (G : GroupoidScheme S)
    {k : Type u} [Field k] (uIso : G.U.left ≅ Spec (CommRingCat.of k)) :
    irreducibleComponents G.R.left :=
  ⟨irreducibleComponent (G.e.left (uIso.inv (IsLocalRing.closedPoint k))),
    irreducibleComponent_mem_irreducibleComponents
      (G.e.left (uIso.inv (IsLocalRing.closedPoint k)))⟩

/-- The identity point belongs to the selected identity component. -/
theorem identity_mem_identityIrreducibleComponent {S : Scheme.{u}} (G : GroupoidScheme S)
    {k : Type u} [Field k] (uIso : G.U.left ≅ Spec (CommRingCat.of k)) :
    G.e.left (uIso.inv (IsLocalRing.closedPoint k)) ∈
      (identityIrreducibleComponent G uIso : Set G.R.left) :=
  mem_irreducibleComponent

/-- The two component-subscheme projections satisfy the source-target compatibility needed for
the ambient composition-domain pullback. -/
theorem componentPullbackToCompositionDomain_condition
    {S : Scheme.{u}} (G : GroupoidScheme S)
    (Z I : irreducibleComponents G.R.left) :
    (Limits.pullback.fst (C := Scheme.{u})
      (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
      (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
        G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left) =
      (Limits.pullback.snd (C := Scheme.{u})
      (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
      (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
        G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) := by
  simpa [Category.assoc] using
    (show
      Limits.pullback.fst (C := Scheme.{u})
          (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
          (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left) =
      Limits.pullback.snd (C := Scheme.{u})
          (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
          (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) from
      Limits.pullback.condition
        (f := G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
        (g := G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left))

/-- The pullback of two irreducible-component subschemes maps canonically to the composition
domain `R ×_{s, U, t} R`. -/
noncomputable def componentPullbackToCompositionDomain
    {S : Scheme.{u}} (G : GroupoidScheme S)
    (Z I : irreducibleComponents G.R.left) :
    Limits.pullback (C := Scheme.{u})
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ⟶
      Limits.pullback (C := Scheme.{u}) G.s.left G.t.left :=
  Limits.pullback.lift
    (Limits.pullback.fst (C := Scheme.{u})
      (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
      (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
        G.R.left.irreducibleComponentSubschemeι Z)
    (Limits.pullback.snd (C := Scheme.{u})
      (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
      (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
        G.R.left.irreducibleComponentSubschemeι I)
    (componentPullbackToCompositionDomain_condition G Z I)

/-- The first projection of the component-pullback map is the inclusion of the first component
subscheme. -/
theorem componentPullbackToCompositionDomain_fst
    {S : Scheme.{u}} (G : GroupoidScheme S)
    (Z I : irreducibleComponents G.R.left) :
    componentPullbackToCompositionDomain G Z I ≫
        Limits.pullback.fst (C := Scheme.{u}) G.s.left G.t.left =
      Limits.pullback.fst (C := Scheme.{u})
          (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
          (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
        G.R.left.irreducibleComponentSubschemeι Z := by
  simpa [componentPullbackToCompositionDomain, Category.assoc] using
    Limits.pullback.lift_fst
      (Limits.pullback.fst (C := Scheme.{u})
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
          G.R.left.irreducibleComponentSubschemeι Z)
      (Limits.pullback.snd (C := Scheme.{u})
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
          G.R.left.irreducibleComponentSubschemeι I)
      (componentPullbackToCompositionDomain_condition G Z I)

/-- The second projection of the component-pullback map is the inclusion of the second component
subscheme. -/
theorem componentPullbackToCompositionDomain_snd
    {S : Scheme.{u}} (G : GroupoidScheme S)
    (Z I : irreducibleComponents G.R.left) :
    componentPullbackToCompositionDomain G Z I ≫
        Limits.pullback.snd (C := Scheme.{u}) G.s.left G.t.left =
      Limits.pullback.snd (C := Scheme.{u})
          (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
          (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
        G.R.left.irreducibleComponentSubschemeι I := by
  simpa [componentPullbackToCompositionDomain, Category.assoc] using
    Limits.pullback.lift_snd
      (Limits.pullback.fst (C := Scheme.{u})
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
          G.R.left.irreducibleComponentSubschemeι Z)
      (Limits.pullback.snd (C := Scheme.{u})
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left) ≫
          G.R.left.irreducibleComponentSubschemeι I)
      (componentPullbackToCompositionDomain_condition G Z I)

/-- The field-based pullback of two component subschemes satisfies the composition-domain
compatibility over `G.U.left` after cancelling the chosen base-field identification. -/
theorem componentPullbackOverField_condition
    {S : Scheme.{u}} (G : GroupoidScheme S) {K : Type u} [Field K]
    (uIso : G.U.left ≅ Spec (CommRingCat.of K))
    (Z I : irreducibleComponents G.R.left) :
    let zOver := G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom
    let iOver := G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom
    Limits.pullback.fst zOver iOver ≫ G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left =
      Limits.pullback.snd zOver iOver ≫ G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left := by
  dsimp
  apply (cancel_mono uIso.hom).1
  simpa [Category.assoc] using
    (show
      Limits.pullback.fst
          (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
          (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom) =
      Limits.pullback.snd
          (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
          (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) from
      Limits.pullback.condition
        (f := G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
        (g := G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom))

/-- The field-based pullback of two component subschemes maps canonically to the groupoid
composition domain `R ×_{s, U, t} R`. -/
noncomputable def componentPullbackOverFieldToCompositionDomain
    {S : Scheme.{u}} (G : GroupoidScheme S) {K : Type u} [Field K]
    (uIso : G.U.left ≅ Spec (CommRingCat.of K))
    (Z I : irreducibleComponents G.R.left) :
    Limits.pullback
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ⟶
      Limits.pullback (C := Scheme.{u}) G.s.left G.t.left :=
  Limits.pullback.lift
    (Limits.pullback.fst
      (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
      (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
        G.R.left.irreducibleComponentSubschemeι Z)
    (Limits.pullback.snd
      (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
      (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
        G.R.left.irreducibleComponentSubschemeι I)
    (componentPullbackOverField_condition G uIso Z I)

/-- The first projection of the field-based pullback comparison is the inclusion of `Z` into the
ambient composition domain. -/
theorem componentPullbackOverFieldToCompositionDomain_fst
    {S : Scheme.{u}} (G : GroupoidScheme S) {K : Type u} [Field K]
    (uIso : G.U.left ≅ Spec (CommRingCat.of K))
    (Z I : irreducibleComponents G.R.left) :
    componentPullbackOverFieldToCompositionDomain G uIso Z I ≫
        Limits.pullback.fst (C := Scheme.{u}) G.s.left G.t.left =
      Limits.pullback.fst
          (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
          (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
        G.R.left.irreducibleComponentSubschemeι Z := by
  simpa [componentPullbackOverFieldToCompositionDomain, Category.assoc] using
    Limits.pullback.lift_fst
      (Limits.pullback.fst
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
          G.R.left.irreducibleComponentSubschemeι Z)
      (Limits.pullback.snd
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
          G.R.left.irreducibleComponentSubschemeι I)
      (componentPullbackOverField_condition G uIso Z I)

/-- The second projection of the field-based pullback comparison is the inclusion of `I` into the
ambient composition domain. -/
theorem componentPullbackOverFieldToCompositionDomain_snd
    {S : Scheme.{u}} (G : GroupoidScheme S) {K : Type u} [Field K]
    (uIso : G.U.left ≅ Spec (CommRingCat.of K))
    (Z I : irreducibleComponents G.R.left) :
    componentPullbackOverFieldToCompositionDomain G uIso Z I ≫
        Limits.pullback.snd (C := Scheme.{u}) G.s.left G.t.left =
      Limits.pullback.snd
          (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
          (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
        G.R.left.irreducibleComponentSubschemeι I := by
  simpa [componentPullbackOverFieldToCompositionDomain, Category.assoc] using
    Limits.pullback.lift_snd
      (Limits.pullback.fst
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
          G.R.left.irreducibleComponentSubschemeι Z)
      (Limits.pullback.snd
        (G.R.left.irreducibleComponentSubschemeι Z ≫ G.s.left ≫ uIso.hom)
        (G.R.left.irreducibleComponentSubschemeι I ≫ G.t.left ≫ uIso.hom) ≫
          G.R.left.irreducibleComponentSubschemeι I)
      (componentPullbackOverField_condition G uIso Z I)

end AlgebraicGeometry.GroupoidScheme
