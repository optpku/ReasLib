/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.Fiber
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.LocalRing.Unibranch
import Mathlib.Tactic.CrossRefAttribute

/-!
# Normalization after strict Henselization

For a local ring `A` and a strict Henselization `Ash`, this leaf records the fiber and generic-point
geometry of `Unibranch.normalization A ⊗[A] Ash`. The fiber classifier is concrete: an embedding of
the normalization residue field determines the kernel of an explicit tensor-product evaluation
map. Only its bijectivity and the prime-incidence conclusions remain proof obligations.

@stack 0C25
-/

@[expose] public section

open Ideal IsLocalRing
open scoped TensorProduct Unibranch

universe u v w

noncomputable section

namespace Unibranch.StrictHenselization

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {Ash : Type v} [CommRing Ash] [Algebra A Ash] [IsStrictHenselizationOf A Ash]

/-- The base change of the normalization of `A_red` to a strict Henselization of `A`. -/
@[stacks 0C25 "normalization base change"]
abbrev normalizationBaseChange := Unibranch.normalization A ⊗[A] Ash

/-- The canonical map from the normalization into its strict-Henselization base change. -/
@[stacks 0C25 "left normalization map"]
abbrev normalizationMap :
    Unibranch.normalization A →+* normalizationBaseChange (A := A) (Ash := Ash) :=
  Algebra.TensorProduct.includeLeftRingHom

/-- The canonical map from the strict Henselization into the normalization base change. -/
@[stacks 0C25 "right strict-Henselization map"]
abbrev strictHenselizationMap :
    Ash →+* normalizationBaseChange (A := A) (Ash := Ash) :=
  (Algebra.TensorProduct.includeRight :
    Ash →ₐ[A] normalizationBaseChange (A := A) (Ash := Ash)).toRingHom

section Fiber

variable {Kbar : Type w} [Field Kbar] [Algebra (ResidueField A) Kbar]
  [IsAlgClosure (ResidueField A) Kbar]

/-- The structural map from `A` to the chosen algebraic closure of its residue field. -/
@[stacks 0C25 "base map to the algebraic closure"]
noncomputable def baseToAlgebraicClosure : A →+* Kbar :=
  (algebraMap (ResidueField A) Kbar).comp (IsLocalRing.residue A)

end Fiber

end Unibranch.StrictHenselization
