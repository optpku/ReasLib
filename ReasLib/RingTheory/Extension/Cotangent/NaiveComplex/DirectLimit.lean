/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.ExtendScalars
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical
public import ReasLib.RingTheory.DirectLimit.Algebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed limits of canonical naive cotangent complexes

@stack 07BQ

This leaf owns the canonical direct-limit model associated to a directed
system of commutative-ring maps `R i → S i`.  It uses `Ring.DirectLimit` and
`Module.DirectLimit` from mathlib; only the cotangent-specific stage maps and
comparison are defined here.  It follows the universe convention of the
presentation-level target-changing map used to construct its stage maps.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped NaiveCotangent

universe u

noncomputable section

namespace Algebra.NaiveCotangent.DirectLimit

variable {I : Type u} [Preorder I]
variable {R S : I → Type u}
variable [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)]
variable {ρ : ∀ i j, i ≤ j → R i →+* R j}
variable {σ : ∀ i j, i ≤ j → S i →+* S j}

/- `Rlim` and `Slim` are local readability notation only.  The public API
uses `Ring.DirectLimit` and the neutral direct-limit algebra owner directly. -/
local notation "Rlim" => Ring.DirectLimit R (fun i j h ↦ ρ i j h)
local notation "Slim" => Ring.DirectLimit S (fun i j h ↦ σ i j h)

namespace Stage

/-- The canonical naive cotangent complex at a stage, extended to the common
target direct-limit ring. -/
@[stacks 07BQ "direct-limit naive cotangent stage"]
noncomputable def complex (i : I) :
    ChainComplex (ModuleCat.{u} Slim) ℕ :=
  -- Local declaration justification (definitional pin): this is the named stage-to-limit
  -- algebra structure; registering it globally would compete with other ambient actions.
  letI : Algebra (S i) Slim :=
    Ring.DirectLimit.Algebra.stageAlgebra (fun i j h ↦ σ i j h) i
  Extension.NaiveCotangent.ExtendScalars.source
    ((Generators.self (R i) (S i) : Generators (R i) (S i) (S i)).toExtension)

end Stage

/-- The ring homomorphism induced on direct limits by a compatible family of stage maps. -/
@[stacks 07BQ "direct-limit algebra map"]
noncomputable abbrev limitHom
    (hcomm :
      ∀ ⦃i j : I⦄ (h : i ≤ j),
        (algebraMap (R j) (S j)).comp (ρ i j h) =
          (σ i j h).comp (algebraMap (R i) (S i))) :
    Rlim →+* Slim :=
  Ring.DirectLimit.map (fun i ↦ algebraMap (R i) (S i)) fun _ _ h ↦ hcomm h

/-- The canonical naive cotangent complex of the direct-limit algebra map. -/
@[stacks 07BQ "direct-limit naive cotangent target"]
noncomputable def targetComplex
    (hcomm :
      ∀ ⦃i j : I⦄ (h : i ≤ j),
        (algebraMap (R j) (S j)).comp (ρ i j h) =
          (σ i j h).comp (algebraMap (R i) (S i))) :
    ChainComplex (ModuleCat.{u} Slim) ℕ :=
  RingHom.naiveCotangent (limitHom (ρ := ρ) (σ := σ) hcomm)

namespace Stage

/-- The degree-`n` module in the common-target naive cotangent complex of a
stage. -/
@[stacks 07BQ "direct-limit naive cotangent stage component"]
noncomputable abbrev component (n : ℕ) (i : I) :
    ModuleCat.{u} Slim :=
  (complex (R := R) (S := S) (σ := σ) i).X n

end Stage

namespace Model

-- Local declaration justification (definitional pin): `Module.DirectLimit` uses a
-- `DecidableEq I`; pinning `Classical.decEq` keeps all components definitionally aligned.

end Model

namespace Comparison

-- Local declaration justification (definitional pin): the comparison components must use the
-- same classical equality decision as the corresponding `Model` direct-limit components.

end Comparison

/-- The first cotangent homology of the direct-limit algebra map, with its
canonical algebra structure kept internal to this owner. -/
@[stacks 07BQ "direct-limit cotangent H1"]
noncomputable abbrev h1Cotangent
    (hcomm :
      ∀ ⦃i j : I⦄ (h : i ≤ j),
        (algebraMap (R j) (S j)).comp (ρ i j h) =
          (σ i j h).comp (algebraMap (R i) (S i))) : Type u :=
  @Algebra.H1Cotangent Rlim Slim _ _
    (limitHom (ρ := ρ) (σ := σ) hcomm).toAlgebra

namespace H1

end H1

end Algebra.NaiveCotangent.DirectLimit
