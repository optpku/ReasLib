/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.Topology.Stratification.Indexed

/-!
# Fibre-degree stratifications of scheme morphisms

This file defines finite closed filtrations whose strata universally classify the ranks of
finite locally free base changes of a scheme morphism.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X S : Scheme.{u}}

/-- A rank-indexed finite closed filtration of the target of `f` whose strata universally
classify the rank of every base change of `f`. -/
structure DegreeStratification (f : X ⟶ S) where
  /-- An upper bound for the ranks occurring in the stratification. -/
  bound : ℕ
  /-- The closed stages, with index zero representing `Z₋₁`. -/
  closedStage : Fin (bound + 2) → Set S
  /-- Every stage of the filtration is closed. -/
  isClosed_closedStage : ∀ i, IsClosed (closedStage i)
  /-- The closed stages form an increasing family. -/
  monotone_closedStage : Monotone closedStage
  /-- The initial stage `Z₋₁` is empty. -/
  closedStage_zero : closedStage 0 = ∅
  /-- The final stage is the whole target. -/
  closedStage_last : closedStage (Fin.last (bound + 1)) = Set.univ
  /-- A base change has rank `r` exactly when its set-theoretic image lies in the
  difference `Zᵣ \ Zᵣ₋₁`. -/
  pullbackRank_iff_range_subset :
    ∀ {T : Scheme.{u}} (r : Fin (bound + 1)) (g : T ⟶ S),
      IsFiniteLocallyFreeOfRank (pullback.snd f g) (r : ℕ) ↔
        Set.range g.base ⊆ closedStage r.succ \ closedStage r.castSucc

namespace DegreeStratification

/-- Construct a degree stratification from explicit closed stages and their defining laws. -/
def ofStages (f : X ⟶ S) (bound : ℕ) (closedStage : Fin (bound + 2) → Set S)
    (isClosed : ∀ i, IsClosed (closedStage i)) (monotone : Monotone closedStage)
    (zero : closedStage 0 = ∅)
    (last : closedStage (Fin.last (bound + 1)) = Set.univ)
    (rank : ∀ {T : Scheme.{u}} (r : Fin (bound + 1)) (g : T ⟶ S),
      IsFiniteLocallyFreeOfRank (pullback.snd f g) (r : ℕ) ↔
        Set.range g.base ⊆ closedStage r.succ \ closedStage r.castSucc) :
    DegreeStratification f where
  bound := bound
  closedStage := closedStage
  isClosed_closedStage := isClosed
  monotone_closedStage := monotone
  closedStage_zero := zero
  closedStage_last := last
  pullbackRank_iff_range_subset := rank

/-- The rank-`r` stratum `Zᵣ \ Zᵣ₋₁` of a degree stratification. -/
def stratum {f : X ⟶ S} (D : DegreeStratification f) (r : Fin (D.bound + 1)) : Set S :=
  D.closedStage r.succ \ D.closedStage r.castSucc

end DegreeStratification

end Scheme.Hom
end AlgebraicGeometry
