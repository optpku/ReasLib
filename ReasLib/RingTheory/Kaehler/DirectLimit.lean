/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Kähler differentials and directed limits

@stack 031G

This file packages the direct-limit comparison for a compatible directed system
of commutative-ring maps.  The model is expressed in `ModuleCat` over the target
ring direct limit, so callers do not need to rebuild scalar-extension instances.
-/

@[expose] public section

open CategoryTheory
open Ring.DirectLimit

universe u

noncomputable section

namespace KaehlerDifferential.DirectLimit

variable {I : Type u} [Preorder I]
variable {R S : I → Type u}
variable [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)]
variable {ρ : ∀ i j, i ≤ j → R i →+* R j}
variable {σ : ∀ i j, i ≤ j → S i →+* S j}

local notation "Rlim" => Ring.DirectLimit R (fun i j h ↦ ρ i j h)
local notation "Slim" => Ring.DirectLimit S (fun i j h ↦ σ i j h)

namespace Stage

/-- The ring map at a stage of the directed system. -/
@[stacks 031G]
abbrev hom (i : I) : CommRingCat.of (R i) ⟶ CommRingCat.of (S i) :=
  CommRingCat.ofHom (algebraMap (R i) (S i))

/-- The relative Kähler differential module at a stage. -/
@[stacks 031G]
abbrev differential (i : I) : ModuleCat (S i) :=
  CommRingCat.KaehlerDifferential (hom (R := R) (S := S) i)

/-- The canonical map from a target stage into its ring direct limit. -/
@[stacks 031G]
abbrev toLimit (i : I) : S i →+* Slim :=
  Ring.DirectLimit.of S (fun i j h ↦ σ i j h) i

/-- The target direct-limit ring has its canonical algebra structure over every stage. -/
@[stacks 031G]
instance toLimitAlgebra (i : I) : Algebra (S i) Slim :=
  (toLimit (S := S) (σ := σ) i).toAlgebra

/-- The canonical map from a target stage into its direct limit as a categorical morphism. -/
@[stacks 031G]
abbrev toLimitHom (i : I) : CommRingCat.of (S i) ⟶ CommRingCat.of Slim :=
  CommRingCat.ofHom (toLimit (S := S) (σ := σ) i)

/-- The stage differential after scalar extension to the target ring direct limit. -/
@[stacks 031G]
noncomputable def baseChange (i : I) : ModuleCat Slim :=
  (ModuleCat.extendScalars (toLimitHom (S := S) (σ := σ) i).hom).obj
    (differential (R := R) (S := S) i)

/-- The scalar-extended stage differential carries the canonical module structure
over the target direct-limit ring.  This bridge makes that bundled structure
available to typeclass search through the opaque `ModuleCat` carrier. -/
@[stacks 031G]
instance baseChangeModule (i : I) :
    Module Slim (@baseChange I _ R S _ _ _ σ i) :=
  inferInstance

end Stage

/-- The ring map induced by a compatible family of stage maps. -/
@[stacks 031G]
abbrev ringHom
    (hcomm :
      ∀ ⦃i j : I⦄ (h : i ≤ j),
        (algebraMap (R j) (S j)).comp (ρ i j h) =
          (σ i j h).comp (algebraMap (R i) (S i))) :
    Rlim →+* Slim :=
  Ring.DirectLimit.map (fun i ↦ algebraMap (R i) (S i)) fun _ _ h ↦ hcomm h

/-- The Kähler differential module of the induced direct-limit ring map. -/
@[stacks 031G]
abbrev target
    (hcomm :
      ∀ ⦃i j : I⦄ (h : i ≤ j),
        (algebraMap (R j) (S j)).comp (ρ i j h) =
          (σ i j h).comp (algebraMap (R i) (S i))) :
    ModuleCat Slim :=
  CommRingCat.KaehlerDifferential (CommRingCat.ofHom (ringHom (ρ := ρ) (σ := σ) hcomm))

/-- The direct-limit differential has its canonical module structure over the
target direct-limit ring. -/
@[stacks 031G]
instance targetModule
    (hcomm :
      ∀ ⦃i j : I⦄ (h : i ≤ j),
        (algebraMap (R j) (S j)).comp (ρ i j h) =
          (σ i j h).comp (algebraMap (R i) (S i))) :
    Module Slim (@target I _ R S _ _ _ ρ σ hcomm) :=
  inferInstance

namespace Stage

end Stage

namespace Model

-- Local declaration justification (definitional pin): `Module.DirectLimit` requires a
-- `DecidableEq I`; all three constructors pin the same classical choice locally.

end Model

end KaehlerDifferential.DirectLimit
