/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisAction
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.DirectImage.BaseChange
public import ReasLib.CategoryTheory.Sites.Cohomology.SectionsComparison
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import Mathlib.CategoryTheory.Sites.Point.Presheaf

/-!
# Galois action on geometric étale cohomology and higher-direct-image stalks

This leaf owns the `G_k`-module structures on `H^j(X_{k̄}, F|_{X_{k̄}})` and on
`(R^j α_* F)_{Spec(k̄)}` for a scheme `X` over `k`, using the pullback action of
`Spec(σ) × id_X` and precomposition of pointed étale lifts.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {k : Type u} [Field k]

/-- The small-étale point of `Spec k` determined by `Spec (AlgebraicClosure k)`. -/
abbrev specPointSmallEtale :
    ((Spec (CommRingCat.of k)).smallEtaleTopology).Point :=
  Scheme.pointSmallEtale (FieldExtension.specMap k (AlgebraicClosure k))

/-- The geometric point `Spec (AlgebraicClosure k) ⟶ Spec k`. -/
abbrev specGeometricPoint : Scheme.GeometricPoint (Spec (CommRingCat.of k)) :=
  Scheme.GeometricPoint.of (AlgebraicClosure k)
    (FieldExtension.specMap k (AlgebraicClosure k))

variable (X : SchemeOverField k)
variable (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
variable (j : ℕ)

/-- Geometric étale cohomology `H^j(X_{k̄}, F|_{X_{k̄}})`. -/
def geometricEtaleCohomology : AddCommGrpCat.{u} :=
  ((etaleAbelianSheafPullback
      (FieldExtension.toSource k (AlgebraicClosure k) X.hom)).obj F).H'
    j (globalEtale (FieldExtension.baseChange k (AlgebraicClosure k) X.hom))

/- Private implementation visibility justification: expose the concrete endpoint transport
body to the exported comparison without introducing a public name or an inference instance. -/

/- Private implementation visibility justification: expose the concrete endpoint transport
body to the exported comparison without introducing a public name or an inference instance. -/

/- Private implementation visibility justification: the concrete comparison exports its body
while its one-use endpoint transports remain private; this changes no inference or assumptions. -/

/- Private implementation visibility justification: the computation rule names the private
endpoint transport used by the concrete comparison, without adding a public implementation API. -/

end AlgebraicGeometry.Scheme.Etale

end
