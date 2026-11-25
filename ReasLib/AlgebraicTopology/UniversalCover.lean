module

public import Mathlib.Topology.Homotopy.Path

@[expose] public section

universe u

open Path.Homotopic.Quotient

/-- The universal-cover candidate over a basepoint is the total space of
endpoint-fixed homotopy classes of paths, indexed by their endpoints. -/
abbrev universalCoverCandidate {B : Type u} [TopologicalSpace B] (b : B) : Type u :=
  Σ x : B, Path.Homotopic.Quotient b x

/-- The endpoint projection of a path-represented point is the path endpoint. -/
@[simp] theorem universalCoverCandidate_mk_fst_eq_endpoint
    {B : Type u} [TopologicalSpace B] (b : B) {x : B} (f : Path b x) :
    (⟨x, mk f⟩ : universalCoverCandidate b).1 = f 1 := by
  simp
