/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.RingTheory.Henselian.StrictHenselian
public import ReasLib.RingTheory.RingHom.IndEtale.Basic

@[expose] public section

/-!
# Strict Henselizations of Local Rings

This module owns the reusable proposition that a local algebra is a strict henselization of its
base, together with its intrinsic existence theorem. It deliberately records only the intrinsic
map property; chosen separable closures and comparison maps are construction-specific data.
-/

open IsLocalRing

universe u v

section

variable (R : Type u) [CommRing R] [IsLocalRing R]
variable (S : Type v) [CommRing S] [Algebra R S]

/-- A local `R`-algebra `S` is a strict henselization of `R` when its structural map is local and
ind-etale, its target is strictly henselian, and it identifies maximal ideals. -/
@[stacks 04GP "strict henselization owner"]
class IsStrictHenselizationOf : Prop extends StrictHenselianLocalRing S,
  IsLocalHom (algebraMap R S) where
  isFilteredColimitOfEtale : RingHom.IndEtale (algebraMap R S)
  map_maximalIdeal :
    Ideal.map (algebraMap R S) (maximalIdeal R) = maximalIdeal S

namespace IsStrictHenselizationOf

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {S : Type v} [CommRing S] [Algebra R S] [IsStrictHenselizationOf R S]

/-- The structural map of a strict henselization is local. -/
@[stacks 04GP "locality of a strict henselization map"]
instance isLocalHom : IsLocalHom (algebraMap R S) :=
  IsStrictHenselizationOf.toIsLocalHom

end IsStrictHenselizationOf

end
