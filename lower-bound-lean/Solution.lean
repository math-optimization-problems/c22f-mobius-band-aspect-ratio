module

public import C22f.Defs
public import C22f.TPatternAndLowerBound


@[expose] public section

namespace PaperMobiusC22f

theorem c22f_lower_bound :
    (∀ lam : ℝ, ∀ I : ℝ × ℝ → R3,
      IsRuledPaperMobiusBand lam I → c22fLower < lam) ∧
    (∀ lam : ℝ, AdmitsKnottedPaperMobiusBand lam → c22fLower < lam) ∧
    ({lam : ℝ | AdmitsKnottedPaperMobiusBand lam}.Nonempty → c22fLower ≤ c22f) :=
  c22f_lower_bound_proof

end PaperMobiusC22f
