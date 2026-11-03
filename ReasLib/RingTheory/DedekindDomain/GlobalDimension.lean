/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GlobalDimension.IdealQuotient
public import ReasLib.RingTheory.GlobalDimension.Injective

@[expose] public section

/-!
# Homological Dimension of Dedekind Domains

@stack 0EX0

Ideals in a Dedekind domain are projective, so ideal quotients have projective dimension at most
one. The ideal-quotient criterion upgrades this to a global-dimension bound, from which the
injective-dimension and higher-Ext views follow uniformly.
-/

open CategoryTheory

universe u

namespace IsDedekindDomain

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

section

variable (M : ModuleCat.{u} R)

end

end IsDedekindDomain
