/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat
public import ReasLib.CategoryTheory.Monoidal.Closed.Source

/-!
# Source-order operations on module Hom complexes

The generic closed-monoidal source-order maps transport canonically across the natural
comparison between ambient and module-valued Hom complexes. This leaf exposes the strict
module-complex forms used in calculations while retaining the generic constructions as their
single conceptual owners.

@stack 0A5Y
@stack 0BYM
@stack 0A62
@stack 0A8I
@stack 0A60
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CochainComplex.HomComplex

namespace CategoryTheory.CochainComplex.InternalHom.Module

variable {R : Type u} [CommRing R]

end CategoryTheory.CochainComplex.InternalHom.Module
