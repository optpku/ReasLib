/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration.Small
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.CardinalGeneration

/-!
# Cardinal generation for quasi-coherent modules on groupoid schemes

This module re-exports flatness of scheme morphisms and the theory of equivariant
quasi-coherent modules on groupoid schemes. It also brings together the smallness
theory for module sheaves with cardinal-bounded local generation and the
definition of the quasi-coherent, cardinal-generated subobjects of a module on
a scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open Scheme.QCoh

noncomputable section

universe u

namespace AlgebraicGeometry
namespace GroupoidScheme
namespace QCoh

end QCoh
end GroupoidScheme
end AlgebraicGeometry
