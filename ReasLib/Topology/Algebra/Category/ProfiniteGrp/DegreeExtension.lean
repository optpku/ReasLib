/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Conj
public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.HatZ
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Degree extensions of the profinite integers

A continuous surjective degree map specifies its actual profinite middle group and closed kernel.
The field-specific Frobenius normalization and arithmetic geometric examples are separate inputs.
-/

@[expose] public section

open CategoryTheory
open scoped Topology

noncomputable section

universe u

namespace ProfiniteGrp

/-- A profinite extension `1 → G → Γ →deg hatZ → 1`, with `G` recovered as `ker(deg)`. -/
structure DegreeExtension where
  /-- The middle profinite group of the extension. -/
  middle : ProfiniteGrp.{u}
  /-- The degree homomorphism `Γ ⟶ hatZ`. -/
  deg : middle ⟶ hatZ.{u}
  /-- The degree homomorphism is surjective. -/
  deg_surjective : Function.Surjective deg

namespace DegreeExtension

variable (S : DegreeExtension.{u})

/-- The kernel of `deg` as a closed subgroup of `Γ`. -/
noncomputable def kerClosed : ClosedSubgroup S.middle where
  toSubgroup := MonoidHom.ker S.deg.hom.toMonoidHom
  isClosed' := IsClosed.preimage S.deg.hom.continuous
      (isClosed_singleton : IsClosed ({1} : Set hatZ.{u}))

/-- The kernel `G = ker(deg)`, as a topological group. -/
abbrev G : Type u := S.kerClosed.toSubgroup

/-- The inclusion `G →ₜ* Γ` of the kernel of `deg`. -/
noncomputable def inl : S.G →ₜ* S.middle :=
  ⟨S.kerClosed.subtype, continuous_subtype_val⟩

/-- A chosen degree-one lift of `1` in `hatZ`. -/
noncomputable def degreeOneLift : S.middle :=
  Classical.choose (S.deg_surjective hatZOne)

end DegreeExtension

end ProfiniteGrp
