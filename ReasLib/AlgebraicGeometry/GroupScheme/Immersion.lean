/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup.Factorization
public import ReasLib.AlgebraicGeometry.GroupScheme.Topology
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Product
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Subset
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism

/-!
# Immersions of group schemes over fields

An immersion between group schemes over a field is a closed immersion. The proof passes to an
algebraic closure and analyzes the scheme-theoretic image of the reduced source.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- Field-extension base change identifies the preimage of a morphism's set-theoretic range with
the range of the base-changed morphism. -/
private theorem baseChange_preimage_range_eq_range
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G' G : SchemeOverField k} (i : G' ⟶ G) :
    (FieldExtension.Over.toSource k K G) ⁻¹' Set.range i.left =
      Set.range (((FieldExtension.Over.functor k K).map i).left) := by
  change (Limits.pullback.fst G.hom (FieldExtension.specMap k K)) ⁻¹' Set.range i.left =
    Set.range
      (Limits.pullback.map G'.hom (FieldExtension.specMap k K) G.hom
        (FieldExtension.specMap k K) i.left (𝟙 _) (𝟙 _)
        (by simpa using Over.w i) (by simp))
  symm
  simpa [Set.range_id, Set.inter_eq_left] using
    (Scheme.Pullback.range_map G'.hom (FieldExtension.specMap k K) G.hom
      (FieldExtension.specMap k K) i.left (𝟙 _) (𝟙 _) (by simp) (by simp))

/-- The projection from a field-extension base change is a quotient map. -/
private theorem baseChange_toSource_isQuotientMap
    {k K : Type u} [Field k] [Field K] [Algebra k K] (X : SchemeOverField k) :
    Topology.IsQuotientMap (FieldExtension.Over.toSource k K X) := by
  change Topology.IsQuotientMap (FieldExtension.toSource k K X.hom)
  simpa [FieldExtension.Over.toSource] using
    (Flat.isQuotientMap_of_surjective (f := FieldExtension.toSource k K X.hom))

end AlgebraicGeometry.GroupScheme
