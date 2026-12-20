/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic

/-!
# Equivariance of field-extension base change

This leaf lifts an endomorphism of `Spec K` over `Spec k` to the corresponding
field-extension base change.  It is independent of Galois theory and can be
used for arbitrary automorphisms of the extension base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Equivariance

/-- Lift an endomorphism of `Spec K` that lies over `Spec k` to the field-extension
base change of a scheme over `k`. -/
noncomputable abbrev map
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))
    (hg : g ≫ FieldExtension.specMap k K = FieldExtension.specMap k K) :
    FieldExtension.baseChange k K f ⟶ FieldExtension.baseChange k K f :=
  pullback.map
    f
    (FieldExtension.specMap k K)
    f
    (FieldExtension.specMap k K)
    (𝟙 X)
    g
    (𝟙 (Spec (CommRingCat.of k)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans hg.symm)

end FieldExtension.Equivariance

end AlgebraicGeometry
