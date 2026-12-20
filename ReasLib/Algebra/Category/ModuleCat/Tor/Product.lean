/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.Algebra.Category.ModuleCat.Tor.TensorAction
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.CrossRefAttribute

/-!
# Products on Tor

The product on `Tor⁽*⁾[R](B, A)` is obtained from the cohomology product on the derived tensor
object `B[0] ⊗[R]^L A[0]`.  The construction layer accepts an explicit monoidal derived-tensor
model; the source-facing product uses the canonical strong-localization model.

@stack 068K
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ModuleCat
open ModuleCat.MonoidalCategory
open scoped DerivedTensorProduct TensorProduct ModuleTor

universe u

-- Local instance justification (instance diamond): select the standard derived-category model
-- only for the Tor product construction.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.ModuleCat.Tor.Product

variable {R : Type u} [CommRing R]
variable {A : Type u} [CommRing A] [Algebra R A]
variable [MonoidalCategory (DerivedCategory (ModuleCat R))]
variable [BraidedCategory (DerivedCategory (ModuleCat R))]

variable [(DerivedCategory.Q : CochainComplex (ModuleCat R) ℤ ⥤
    DerivedCategory (ModuleCat R)).Monoidal]

local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R)
local notation "DMod" => DerivedCategory (ModuleCat R)
local notation "Cpx" => CochainComplex (ModuleCat R) ℤ
local notation "single₀" => DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)
set_option quotPrecheck false in
local notation "TorA(" n ")" => ((CategoryTheory.Tor (ModuleCat R) n).flip.obj (of R A))

variable (A)

/-- Right tensoring a degree-zero single complex remains a degree-zero single complex. -/
@[stacks 068K "right tensor comparison for degree-zero complexes"]
noncomputable def singleRightComplexIso (M N : ModuleCat R) :
    ((MonoidalCategory.tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor (ModuleCat R) (0 : ℤ)).obj M) ≅
      (CochainComplex.singleFunctor (ModuleCat R) (0 : ℤ)).obj
        (of R ((↑M) ⊗[R] ↑N)) :=
  (HomologicalComplex.singleMapHomologicalComplex
    (MonoidalCategory.tensorRight N) (ComplexShape.up ℤ) (0 : ℤ)).app M

/-- The canonical degree-zero unit map induced by the structure map `R →ₐ[R] B`. -/
@[stacks 068K "canonical Tor unit"]
abbrev unit (B : Type u) [CommRing B] [Algebra R B] :
    Tor⁽0⁾[R](R, A) ⟶ Tor⁽0⁾[R](B, A) :=
  (TorA(0)).map (ofHom (Algebra.ofId R B).toLinearMap)

section FirstVariableMaps

variable {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
variable (g : B →ₐ[R] C)

end FirstVariableMaps

end CategoryTheory.ModuleCat.Tor.Product
