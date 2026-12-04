/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Module.IdealPower.Quotient
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CompletionMap
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completeness and cohomology on schemes

This module gathers the derived completeness and completion-map interfaces
used for quasicoherent ideals on locally Noetherian schemes. It also
re-exports ideal-power quotients of modules, pseudo-coherent complexes, and
derived sections and hypercohomology on opens of a ringed space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits RingedSite.Hom.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace DerivedCompletion

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (𝓘 : X.IdealSheafData) [𝓘.toModule.IsQuasicoherent]

end DerivedCompletion
end ModuleDerived
end Scheme
end AlgebraicGeometry
