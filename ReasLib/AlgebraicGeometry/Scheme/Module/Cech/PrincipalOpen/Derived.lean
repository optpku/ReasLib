/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.Acyclicity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.Functoriality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ClosedSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.RingedSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory SheafOfModules.ClosedSubset
open SheafOfModules.ClosedSubset.SupportedDerived

noncomputable section

universe u

namespace ModuleCech

variable {X : Scheme.{u}}

/-- The common closed zero locus of a finite family of global sections. -/
def ofSectionsZeroLocus {c : ℕ} (f : Fin c → Γ(X, ⊤)) : TopologicalSpace.Closeds X :=
  ⟨X.zeroLocus (Set.range f), X.zeroLocus_isClosed _⟩

end ModuleCech

end
