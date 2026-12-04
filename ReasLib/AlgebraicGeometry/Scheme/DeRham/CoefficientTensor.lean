/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DifferentialGradedAlgebra
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor

/-!
# Derived tensor of de Rham coefficients

This module collects the imports for tensoring de Rham coefficient complexes.
It re-exports the two-variable derived tensor for sheaves of modules and its
comparison with the functor obtained by fixing a representative of the right factor.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open RingedSite.Hom
-- Local instance justification (defeq pin): all tensor expressions use the canonical derived category of the coefficient sheaf presentation.

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.DeRham.CanonicalTensor
variable {X S : Scheme.{u}} (p : X ⟶ S)

-- Local instance justification (defeq pin): use the fixed total-left-derived tensor of this coefficient category, whose existence is the named K-flat resolution obligation above.

-- Local instance justification (defeq pin): compare the two canonical derivations using their specified counits, rather than choosing an unrelated tensor isomorphism.

end AlgebraicGeometry.Scheme.DeRham.CanonicalTensor
