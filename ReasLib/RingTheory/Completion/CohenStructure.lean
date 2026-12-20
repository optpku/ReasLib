/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.RegularLocalRing.Parameters

@[expose] public section

/-!
# Cohen Structures

This module packages the reusable finite regular complete-local source in a
Cohen-structure argument as an algebra map, rather than fixing a chosen
subring of the target.

@stack 032D
-/

universe u v

open IsLocalRing

namespace Algebra

/-- A finite regular complete-local source for an algebra.  The source map is
local, injective, and induces a bijection on residue fields. -/
@[stacks 032D]
class IsCohenStructure (A : Type u) (R : Type v)
    [CommRing A] [CommRing R] [IsLocalRing R] [Algebra A R] : Prop where
  /-- The source is a complete local ring. -/
  completeLocal : IsCompleteLocalRing A
  /-- The source is a regular local ring. -/
  regularLocal : IsRegularLocalRing A
  /-- The structure map is local. -/
  localHom : IsLocalHom (algebraMap A R)
  /-- The structure map is injective. -/
  algebraMap_injective : Function.Injective (algebraMap A R)
  /-- The structure map induces a bijection on residue fields. -/
  residueField_bijective :
    Function.Bijective (ResidueField.map (algebraMap A R))
  /-- The target is finite as a module over the source. -/
  moduleFinite : Module.Finite A R

end Algebra

namespace Algebra.IsCohenStructure

/-- A Cohen structure has a local structure map. -/
instance toIsLocalHom
    {A : Type u} {R : Type v} [CommRing A] [CommRing R] [IsLocalRing R]
    [Algebra A R] [h : Algebra.IsCohenStructure A R] :
    IsLocalHom (algebraMap A R) := h.localHom

/-- The target of a Cohen structure is finite over its source. -/
instance toModuleFinite
    {A : Type u} {R : Type v} [CommRing A] [CommRing R] [IsLocalRing R]
    [Algebra A R] [h : Algebra.IsCohenStructure A R] : Module.Finite A R :=
  h.moduleFinite

end Algebra.IsCohenStructure

namespace IsCompleteLocalRing

end IsCompleteLocalRing
