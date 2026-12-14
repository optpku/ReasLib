/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Godement.Step
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.AlternatingCoface
public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Evaluation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.Topology.Sheaf.Flasque
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv.Functor
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv.QuasiIso
public import ReasLib.CategoryTheory.Adjunction.CosimplicialResolution.Contraction
public import ReasLib.CategoryTheory.Pi.Preadditive
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalHomotopy
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalSupport
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Godement double complex

The Godement resolution may be applied termwise to an arbitrary cochain complex.  After extending
the nonnegative resolution direction by zero, this gives a double complex whose first direction is
the Godement direction and whose second direction is the original cochain direction.  This file
owns that double complex, its totalization, and the functorial comparison from the original complex.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open ComplexShape HomologicalComplex
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Godement

end AlgebraicGeometry.RingedSpace.Godement
