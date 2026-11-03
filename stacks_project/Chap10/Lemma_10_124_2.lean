/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import ReasLib.RingTheory.KrullDimension.Fiber
public import ReasLib.RingTheory.Spectrum.Maximal.Over

/-!
# Quasi-finite local maps and finite localizations

@stack 052V
-/

/-!
# A local Zariski main theorem criterion

@stack 052V
-/

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open IsLocalRing

universe u v

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
variable [Algebra.EssFiniteType R S]

local notation "ClosedFiber" => Ideal.Fiber (maximalIdeal R) S

/-
Domain-style sampling:
- primary domain: local quasi-finite algebra maps and Zariski-main finiteness over local rings;
- sampled owner declarations:
  `Ideal.Fiber`,
  `Algebra.QuasiFiniteAt`,
  `Algebra.EssFiniteType`,
  `Algebra.EssFiniteType.essFiniteType_iff_exists_subalgebra`,
  `exists_finite_subalgebra_of_integralClosure_with_zariskiMain_properties`;
- best owner abstraction: the closed fiber is the canonical owner `Ideal.Fiber`, and the decisive
  local finiteness condition is the owner predicate `Algebra.QuasiFiniteAt R (maximalIdeal S)`,
  while the source-facing finite-localization conclusion is organized through `Subalgebra R S`
  together with `IsLocalization`;
- source/core/bridge triage:
  `source-facing`: the existence of a finite `R`-subalgebra of `S` whose localization is `S`;
  `core/canonical`: `Ideal.Fiber`, `Algebra.QuasiFiniteAt`, `Algebra.EssFiniteType`,
    `Subalgebra R S`, and `IsLocalization`;
  `bridge/view`: the local closed-fiber hypotheses imply the canonical quasi-finite owner at
  `maximalIdeal S`, which then feeds the Zariski-main finite-localization argument;
- primitive data: the local map, the essentially finite type owner, the finite residue-field
  extension `ResidueField R → ResidueField S`, and the canonical closed fiber `ClosedFiber`;
- derived API: quasi-finiteness at `maximalIdeal S` and the resulting finite-subalgebra
  localization witness.
-/

end
