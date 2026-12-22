/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup.Factorization
public import ReasLib.AlgebraicGeometry.GroupScheme.Topology
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Product
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Reduced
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

/-- The projection from a field-extension base change is a quotient map. -/
private theorem baseChange_toSource_isQuotientMap
    {k K : Type u} [Field k] [Field K] [Algebra k K] (X : SchemeOverField k) :
    Topology.IsQuotientMap (FieldExtension.Over.toSource k K X) := by
  change Topology.IsQuotientMap (FieldExtension.toSource k K X.hom)
  simpa [FieldExtension.Over.toSource] using
    (Flat.isQuotientMap_of_surjective (f := FieldExtension.toSource k K X.hom))

end AlgebraicGeometry.GroupScheme
