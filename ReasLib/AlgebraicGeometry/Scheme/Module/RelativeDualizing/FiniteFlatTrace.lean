/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.TraceSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.TraceComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf

/-!
# Imports for trace maps of finite flat morphisms

This module brings together the imports for the trace section of the
relative dualizing sheaf and for comparing finite trace maps in the
derived category with quasi-coherent cohomology. It also re-exports the
structure sheaf as an object of that derived category in degree zero.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.DerivedQCoh
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

open AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf
