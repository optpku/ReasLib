/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Algebraization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable (A : SequentialInverseSystem CommRingCat.{u})
variable (A_lim : LimitCone A)
variable (h_surjective : A.Surjective)
variable (h_kernel : A.KernelLocallyNilpotent)

variable (X : Scheme.{u}) (f : X ⟶ Spec A_lim.cone.pt)
variable [IsSeparated f] [Scheme.Hom.FinitePresentation f]

variable (Xn : ℕ → Scheme.{u})
variable (p : ∀ n, Xn n ⟶ X)
variable (q : ∀ n, Xn n ⟶ Spec (A.obj (Opposite.op n)))
variable (h_pullback : ∀ n,
  IsPullback (q n) (p n) (Spec.map (A_lim.cone.stageMap n)) f)
variable (h_closed : ∀ n, IsClosedImmersion (p n))

variable (i : ∀ n, Xn n ⟶ Xn (n + 1))
variable (hiX : ∀ n, i n ≫ p (n + 1) = p n)
variable (hiA : ∀ n,
  i n ≫ q (n + 1) = q n ≫ Spec.map (A.stepMap n))

variable (Kn : ∀ n, RingedSpace.ModuleDerived (Xn n).toRingedSpace)

variable (h_support : ∀ n, ∃ Z : TopologicalSpace.Closeds (Xn n),
  ClosedSubset.IsProperOver (q n) Z ∧
    RingedSpace.ModuleDerived.IsSupportedOn (Kn n) (Z : Set (Xn n)))

/- Remark 38.29.7: a compatible system of relatively pseudo-coherent complexes with proper
support on the thickenings algebraizes to a relatively pseudo-coherent complex with proper
support over the limit, compatibly with the transition maps. -/

end AlgebraicGeometry.Scheme.ModuleDerived
