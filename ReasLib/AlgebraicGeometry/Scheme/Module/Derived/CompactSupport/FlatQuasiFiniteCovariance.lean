/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FlatQuasiFinite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.OpenRestriction

/-!
# Pullback and open restriction for compact supports

This module gathers the flat and quasi-finite morphism interfaces with derived
quasicoherent pullback and pullback of coherent modules. It also exports the
open-restriction interface for compactly supported pushforward, including
composition of a source open immersion with the open immersion of a compactification.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.ObjectProperty.FullSubcategory
open DerivedCategory
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

open Scheme.Compactification.Of

variable {S : Scheme.{u}} [IsNoetherian S]
variable {U X Y : Scheme.FiniteTypeSeparatedOver S}

namespace FlatQuasiFiniteCovariance

namespace Model

end Model

end FlatQuasiFiniteCovariance

end CompactSupport

end ModuleDerived

end Scheme

end AlgebraicGeometry
