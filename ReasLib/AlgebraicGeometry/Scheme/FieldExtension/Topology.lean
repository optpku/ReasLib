/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import ReasLib.AlgebraicGeometry.Scheme.OverField
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Topology of field-extension base changes

This file records range comparison and compactness descent for base changes of schemes over
fields.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FieldExtension.Over

/-- Field-extension base change identifies the preimage of the range of a morphism over the
base field with the range of its base change. -/
theorem preimage_range_map
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X' X : AlgebraicGeometry.SchemeOverField k} (i : X' ⟶ X) :
    (toSource k K X) ⁻¹' Set.range i.left =
      Set.range (((functor k K).map i).left) := by
  change (Limits.pullback.fst X.hom (FieldExtension.specMap k K)) ⁻¹' Set.range i.left =
    Set.range
      (Limits.pullback.map X'.hom (FieldExtension.specMap k K) X.hom
        (FieldExtension.specMap k K) i.left (𝟙 _) (𝟙 _)
        (by simp) (by simp))
  symm
  have hRange : Set.range (⇑(𝟙 (Spec (CommRingCat.of K)))) = Set.univ := Set.range_id
  simpa only [hRange, Set.preimage_univ, Set.inter_univ] using
    (Scheme.Pullback.range_map (f := X'.hom) (g := FieldExtension.specMap k K)
      X.hom (FieldExtension.specMap k K) i.left (𝟙 _) (𝟙 _) (by simp) (by simp))

end AlgebraicGeometry.FieldExtension.Over
