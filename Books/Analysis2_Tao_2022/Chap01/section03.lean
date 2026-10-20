module

public import ReasLib.Topology.Neighborhood
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

universe u

section Chap01
section Section03

variable {X : Type u} [MetricSpace X]

/- Definition 1.15 (Relative topology). Let `(X,d)` be a metric space and let `Y`
be a subset of `X`. The induced metric subspace on `Y` is the metric space `(Y, d`
restricted to `Y x Y`). A subset `E` of `Y` is relatively open in `Y` if for every
`y` in `E` there exists `r > 0` such that `{z in Y | dist y z < r}` is contained in
`E`. A subset `E` of `Y` is relatively closed in `Y` if it is closed in the induced
metric space, equivalently if `Y \ E` is relatively open in `Y`. Used in Proposition 1.18. -/
#check (Subtype : (X → Prop) → Type u)

/- Definition 1.15 (Induced metric). The subtype inherits the ambient metric. -/
#check (Subtype.metricSpace : ∀ {X : Type u} {p : X → Prop} [MetricSpace X],
  MetricSpace (Subtype p))

/- Definition 1.15 (Relative openness). -/
#check (IsRelOpen : Set X → Set X → Prop)

/- Definition 1.15 (Relative closedness). -/
#check (IsRelClosed : Set X → Set X → Prop)

/- Helper for Proposition 1.18: preimage of an intersection with `Y` under the
subtype inclusion equals the preimage of the first set. -/
#check (Subtype.preimage_coe_inter_self : ∀ {X : Type u} (Y V : Set X),
  Set.preimage (Subtype.val : {x // Y x} → X) (Set.inter V Y) =
    Set.preimage (Subtype.val : {x // Y x} → X) V)

/-- Proposition 1.18. Let `(X,d)` be a metric space, let `Y` be a subset of `X`,
and let `E` be a subset of `Y`. (a) `E` is open in the subspace metric space on
`Y` iff there exists an open set `V` in `X` such that `E = Set.inter V Y`. (b)
`E` is closed in the subspace metric space on `Y` iff there exists a closed set
`K` in `X` such that `E = Set.inter K Y`. -/
theorem relOpen_relClosed_iff_eq_inter {Y E : Set X} :
    (IsRelOpen Y E ↔ ∃ V : Set X, IsOpen V ∧ E = Set.inter V Y) ∧
      (IsRelClosed Y E ↔ ∃ K : Set X, IsClosed K ∧ E = Set.inter K Y) := by
  exact ⟨isRelOpen_iff_eq_inter, isRelClosed_iff_eq_inter⟩

/- Proposition 1.18 (a). Relative openness is intersection with an ambient open set. -/
#check (isRelOpen_iff_eq_inter : ∀ {Y E : Set X},
  IsRelOpen Y E ↔ ∃ V : Set X, IsOpen V ∧ E = Set.inter V Y)

/- Proposition 1.18 (b). Relative closedness is intersection with an ambient closed set. -/
#check (isRelClosed_iff_eq_inter : ∀ {Y E : Set X},
  IsRelClosed Y E ↔ ∃ K : Set X, IsClosed K ∧ E = Set.inter K Y)

end Section03
end Chap01
