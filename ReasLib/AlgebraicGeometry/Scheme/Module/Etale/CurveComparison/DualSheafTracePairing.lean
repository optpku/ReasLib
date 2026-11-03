/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsHomCohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NormalizedYonedaTrace
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualDualSheafTrace
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X C : SchemeOverField k) [Curve C] [Smooth C.hom] 
variable  [IsOpenImmersion j]
variable (n : ℕ) (hpos : 0 < n) (hn : IsUnit (n : k))

end ActualDualSheafTrace
