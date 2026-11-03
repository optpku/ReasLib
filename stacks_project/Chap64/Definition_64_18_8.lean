/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Adic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.CompactSupport
import Mathlib.Tactic.CrossRefAttribute
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

section Global

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable {X : SchemeOverField k} [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
variable [IsNoetherian X.left]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})]

/- Definition 64.18.8 (1): if X is a separated scheme of finite type over an
algebraically closed field k and F is a ℤ_[ℓ]-sheaf on X, the ℓ-adic cohomology
is H^i(X, F) := lim_n H^i(X, F_n). -/
@[stacks 03UT] #check (AlgebraicGeometry.Scheme.Etale.ZEllSheaf.cohomology :
  ZEllSheaf X.left ℓ → ℕ → AddCommGrpCat.{u})

end Global

section CompactSupport

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable {X : SchemeOverField k} [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
variable [IsNoetherian X.left]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/- Definition 64.18.8 (2): in the same setting, compactly supported ℓ-adic
cohomology is H_c^i(X, F) := lim_n H_c^i(X, F_n), computed as the inverse limit
of the cohomology of the extension by zero of each stage along a
compactification. -/

/- Definition 64.18.8 (3): if F = F' ⊗ ℚ_[ℓ] for a ℤ_[ℓ]-sheaf F', then
H_c^i(X, F) := H_c^i(X, F') ⊗[ℤ_[ℓ]] ℚ_[ℓ], as extension of scalars of the
ℤ_[ℓ]-module H_c^i(X, F'). -/

/- Compactification is a presentation choice: any two choices give isomorphic
compactly supported ℓ-adic cohomology groups. -/

end CompactSupport
