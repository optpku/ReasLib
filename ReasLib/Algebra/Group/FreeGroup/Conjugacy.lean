module
public import ReasLib.Algebra.Group.FreeGroup.Powers

@[expose] public section

namespace FreeGroup

noncomputable section

-- Local instance justification (noncanonical choice): the reduced-word norm requires decidable equality for arbitrary generator types.
local instance conjugacyDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

/-- If two elements of a free group do not commute, then there is an integer from
which onward the reduced-word lengths of the conjugates `w⁻ᵐ * u * wᵐ` form a
strictly increasing sequence. The result is obtained by first conjugating `w`
to a cyclically reduced element and then using the surviving initial and
terminal copies in sufficiently large powers; failure of such a tail would
force `u` and `w` to commute. -/
theorem exists_conjugate_power_tail_strictMono_norm_of_not_commute
    {ι : Type*} (u w : FreeGroup ι) (huw : ¬ Commute u w) :
    ∃ n : ℤ,
      StrictMono fun k : ℕ ↦
        norm (w ^ (-(n + k : ℤ)) * u * w ^ (n + k : ℤ)) := sorry

end
end FreeGroup
