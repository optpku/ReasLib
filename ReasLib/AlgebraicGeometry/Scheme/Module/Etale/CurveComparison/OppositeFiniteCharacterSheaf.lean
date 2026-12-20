/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.StalkComparison
public import Mathlib.Algebra.Module.CharacterModule

/-!
# Opposite-ring actions on additive characters

The additive characters of a left `R`-module `M` are additive maps from
`M` to the rational circle `ℚ/ℤ`. They form a right `R`-module, expressed
as a left module over `Rᵐᵒᵖ`, by precomposing characters with left scalar
multiplication on `M`. Precomposition by an `R`-linear map gives an
`Rᵐᵒᵖ`-linear map in the reverse direction. The module also shows that
`Rᵐᵒᵖ` is finite when `R` is finite and sets up the small étale site
and sheafification hypotheses for using these coefficients.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u v

namespace ActualOppositeCharacter

/-- The additive character carrier, kept distinct so its canonical RIGHT
scalar action cannot be confused with the commutative character-module instance. -/
def Carrier (M : Type v) [AddCommGroup M] := CharacterModule M

instance (M : Type v) [AddCommGroup M] : AddCommGroup (Carrier M) :=
  inferInstanceAs (AddCommGroup (CharacterModule M))

instance (M : Type v) [AddCommGroup M] :
    FunLike (Carrier M) M (AddCircle (1 : ℚ)) :=
  inferInstanceAs (FunLike (CharacterModule M) M (AddCircle (1 : ℚ)))

variable (R : Type u) [Ring R]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- Right scalar multiplication is precomposition by LEFT multiplication on M. -/
def scalar (r : Rᵐᵒᵖ) (χ : Carrier M) : Carrier M :=
  (show CharacterModule M from χ).comp
    { toFun := fun m ↦ r.unop • m
      map_zero' := smul_zero _
      map_add' := smul_add _ }

/-- The opposite multiplication order is essential for associativity. -/
instance rightModule : Module Rᵐᵒᵖ (Carrier M) where
  smul := scalar R M
  one_smul := by
    intro χ
    apply DFunLike.ext
    intro m
    change χ ((1 : R) • m) = χ m
    rw [one_smul]
  mul_smul := by
    intro r s χ
    apply DFunLike.ext
    intro m
    change χ ((s.unop * r.unop) • m) = χ (s.unop • (r.unop • m))
    rw [mul_smul]
  smul_zero := by intros; apply DFunLike.ext; intro m; rfl
  smul_add := by intros; apply DFunLike.ext; intro m; rfl
  zero_smul := by
    intro χ
    apply DFunLike.ext
    intro m
    change (show CharacterModule M from χ) ((0 : R) • m) = 0
    rw [zero_smul, map_zero]
  add_smul := by
    intro r s χ
    apply DFunLike.ext
    intro m
    change (show CharacterModule M from χ) ((r.unop + s.unop) • m) = _
    rw [add_smul, map_add]
    rfl

@[simp] theorem scalar_apply (r : Rᵐᵒᵖ) (χ : Carrier M) (m : M) :
    (r • χ) m = χ (r.unop • m) := rfl

/-- Character precomposition reverses maps and changes coefficient handedness. -/
def map {N : Type v} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Carrier N →ₗ[Rᵐᵒᵖ] Carrier M where
  toFun χ := (show CharacterModule N from χ).comp f.toAddMonoidHom
  map_add' := by intros; rfl
  map_smul' := by
    intro r χ
    apply DFunLike.ext
    intro m
    change χ (r.unop • f m) = χ (f (r.unop • m))
    rw [f.map_smul]

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [Finite R]

/-- Opposite scalars retain the same finite underlying set. -/
instance oppositeFinite : Finite Rᵐᵒᵖ :=
  Finite.of_injective MulOpposite.unop MulOpposite.unop_injective

end ActualOppositeCharacter

namespace ActualOppositeCharacterSheaf
variable {X : Scheme.{u}} [ConnectedSpace X]
variable (R : Type (u + 1)) [Ring R] [Finite R]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Rᵐᵒᵖ)]
variable (x : GeometricPoint X)

end ActualOppositeCharacterSheaf
