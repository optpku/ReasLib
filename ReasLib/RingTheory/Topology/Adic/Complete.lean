/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import ReasLib.RingTheory.Topology.Adic.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Complete admissible and adic topological rings
-/

@[expose] public section

open scoped Topology

universe u

namespace TopologicalRing

section

variable {R : Type u} [CommRing R] [TopologicalSpace R]

/-- An admissible topological ring is a complete separated pre-admissible topological ring. -/
@[stacks 07E8 "(6), admissible ring"]
class IsAdmissibleRing (R : Type u) [CommRing R] [TopologicalSpace R] : Prop
    extends IsPreadmissibleRing R where
  /-- The ambient topology is separated. -/
  isT2 : T2Space R
  /-- The ambient additive uniformity is complete. -/
  isComplete : @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R)

/-- An adic topological ring has a complete and separated defining adic ideal. -/
@[stacks 07E8 "(8), adic ring"]
class IsAdicRing (R : Type u) [CommRing R] [TopologicalSpace R] : Prop
    extends IsTopologicalRing R where
  /-- An adic ring has a complete defining adic ideal. -/
  exists_ideal_isAdicComplete : ∃ I : Ideal R, IsAdic I ∧ IsAdicComplete I R

/-- An adic ring is separated. -/
@[stacks 07E8 "separatedness of an adic ring"]
instance instT2SpaceOfIsAdicRing [IsAdicRing R] : T2Space R := by
  obtain ⟨I, hI, hcomplete⟩ := IsAdicRing.exists_ideal_isAdicComplete (R := R)
  exact hI.isHausdorff_iff.mp hcomplete.toIsHausdorff

/-- An adic ring is complete for its ambient additive uniformity. -/
@[stacks 07E8 "completeness of an adic ring"]
instance instCompleteSpaceOfIsAdicRing [IsAdicRing R] :
    @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) := by
  obtain ⟨I, hI, hcomplete⟩ := IsAdicRing.exists_ideal_isAdicComplete (R := R)
  letI : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  letI : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  exact hI.isPrecomplete_iff.mp hcomplete.toIsPrecomplete

end

end TopologicalRing
