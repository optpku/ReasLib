/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Filtration.DifferentialObject
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors

/-!
# Submodule Filtrations on Homological Complexes of Modules

This file packages decreasing families of submodules as filtered objects and extends the
construction degreewise to an arbitrary homological complex of `ModuleCat`.  The lower-level
map API applies to different source and target modules, so filtered complex differentials and
filtered complex maps use the same canonical construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uR uM uι

namespace ModuleCat.SubmoduleFiltration

variable {R : Type uR} [Ring R]
variable {M N : Type uM}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear map preserves two decreasing submodule families when it maps each source stage
into the target stage with the same index. -/
def Preserves (f : M →ₗ[R] N) (F : ℤ → Submodule R M) (G : ℤ → Submodule R N) : Prop :=
  ∀ p : ℤ, Submodule.map f (F p) ≤ G p

section Composition

variable {P : Type uM} [AddCommGroup P] [Module R P]

end Composition

end ModuleCat.SubmoduleFiltration

namespace HomologicalComplex

variable {R : Type uR} [Ring R]
variable {ι : Type uι} {c : ComplexShape ι}

/-- A decreasing submodule filtration on every term of a homological complex, preserved by
all of its differentials. -/
@[stacks 012B "submodule filtration of a ModuleCat homological complex"]
structure SubmoduleFiltration (K : HomologicalComplex (ModuleCat.{uM} R) c) where
  /-- The `p`-th submodule in homological degree `i`. -/
  submodule : ∀ i : ι, ℤ → Submodule R (K.X i)
  /-- The filtration in every homological degree is decreasing. -/
  antitone (i : ι) : Antitone (submodule i)
  /-- Every differential preserves every filtration stage. -/
  d_preserves (i j : ι) : ModuleCat.SubmoduleFiltration.Preserves
    (K.d i j).hom (submodule i) (submodule j)

namespace SubmoduleFiltration

variable {K L Q : HomologicalComplex (ModuleCat.{uM} R) c}

/-- The filtered object carried by one term of a submodule-filtered homological complex. -/
noncomputable def term (F : SubmoduleFiltration K) (i : ι) :
    CategoryTheory.FilteredObject (ModuleCat.{uM} R) ℤᵒᵖ :=
  ModuleCat.SubmoduleFiltration.object (F.submodule i) (F.antitone i)

/-- A complex map preserves submodule filtrations when every component preserves every stage. -/
def Preserves (F : SubmoduleFiltration K) (G : SubmoduleFiltration L) (f : K ⟶ L) : Prop :=
  ∀ i : ι, ModuleCat.SubmoduleFiltration.Preserves
    (f.f i).hom (F.submodule i) (G.submodule i)

end SubmoduleFiltration

end HomologicalComplex
