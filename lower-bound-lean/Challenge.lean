module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Challenge: Shortest Paper Möbius Band Lower Bound (`C_22f >= √3`)

Canonical statement for `teorth/optimizationproblems` constant `22f`:
every embedded flat ruled paper Möbius band of width `1` and aspect ratio `λ` in `ℝ³`
satisfies `√3 < λ` (Schwartz, *Annals of Mathematics* 201 (2025), 291–305), hence `√3`
is a strict lower bound for every admissible knotted-boundary paper Möbius band.
-/

@[expose] public section

namespace PaperMobiusC22f

/-- Ambient three-dimensional Euclidean space `ℝ³`. -/
abbrev R3 := Fin 3 → ℝ

/-- Proof that `0 < 3` for the first coordinate index of `ℝ³`. -/
theorem lt_three_zero : 0 < 3 := Nat.zero_lt_succ 2
/-- Proof that `1 < 3` for the second coordinate index of `ℝ³`. -/
theorem lt_three_one : 1 < 3 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
/-- Proof that `2 < 3` for the third coordinate index of `ℝ³`. -/
theorem lt_three_two : 2 < 3 := Nat.lt_succ_self 2

/-- First coordinate index `0 ∈ Fin 3` of `ℝ³`. -/
def idx0 : Fin 3 := ⟨0, lt_three_zero⟩
/-- Second coordinate index `1 ∈ Fin 3` of `ℝ³`. -/
def idx1 : Fin 3 := ⟨1, lt_three_one⟩
/-- Third coordinate index `2 ∈ Fin 3` of `ℝ³`. -/
def idx2 : Fin 3 := ⟨2, lt_three_two⟩

/-- Standard Euclidean distance on `ℝ³`. -/
noncomputable def eucDist (p q : R3) : ℝ :=
  Real.sqrt ((p idx0 - q idx0) ^ 2 + (p idx1 - q idx1) ^ 2 + (p idx2 - q idx2) ^ 2)

/-- Deck-group equivalence on the universal cover `ℝ × [0, 1]` of the flat Möbius band
`M_λ = ([0, λ] × [0, 1]) / ((0, y) ~ (λ, 1 - y))`. -/
def MobiusEquiv (lam : ℝ) (p q : ℝ × ℝ) : Prop :=
  ∃ m : ℤ,
    (q.1 = p.1 + ((m + m : ℤ) : ℝ) * lam ∧ q.2 = p.2) ∨
    (q.1 = p.1 + ((m + m + 1 : ℤ) : ℝ) * lam ∧ q.2 = 1 - p.2)

/-- An embedded flat ruled paper Möbius band of width `1` and aspect ratio `lam > 0` in `ℝ³`
(Schwartz, *Annals of Mathematics* 201 (2025), §2.1):
1. `I` descends to the flat Möbius band `M_lam`,
2. `I` is injective on `M_lam`,
3. `I` is 1-Lipschitz (short) on `ℝ × [0, 1]` with respect to Euclidean distance,
4. `M_lam` admits a continuous foliation by disjoint straight-line pre-bends joining
   `(b s, 0)` to `(a s, 1)` mapped linearly and isometrically onto straight segments in `ℝ³`. -/
def IsRuledPaperMobiusBand (lam : ℝ) (I : ℝ × ℝ → R3) : Prop :=
  0 < lam ∧
  (∀ x y : ℝ, I (x + lam, 1 - y) = I (x, y)) ∧
  (∀ x₁ y₁ x₂ y₂ : ℝ, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
    I (x₁, y₁) = I (x₂, y₂) → MobiusEquiv lam (x₁, y₁) (x₂, y₂)) ∧
  (∀ x₁ y₁ x₂ y₂ : ℝ, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
    eucDist (I (x₁, y₁)) (I (x₂, y₂)) ≤ Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) ∧
  ∃ b a : ℝ → ℝ,
    Continuous b ∧ Continuous a ∧
    (∀ s : ℝ, b (s + 1) = a s + lam ∧ a (s + 1) = b s + lam) ∧
    (∀ s₁ s₂ u₁ u₂ : ℝ, u₁ ∈ Set.Icc (0 : ℝ) 1 → u₂ ∈ Set.Icc (0 : ℝ) 1 →
      MobiusEquiv lam ((1 - u₁) * b s₁ + u₁ * a s₁, u₁)
        ((1 - u₂) * b s₂ + u₂ * a s₂, u₂) →
      ∃ k : ℤ, s₂ = s₁ + (k : ℝ)) ∧
    (∀ s u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 →
      I ((1 - u) * b s + u * a s, u) =
        fun i => (1 - u) * I (b s, 0) i + u * I (a s, 1) i) ∧
    (∀ s : ℝ, eucDist (I (b s, 0)) (I (a s, 1)) = Real.sqrt ((a s - b s) ^ 2 + 1))

/-- The boundary curve `x ↦ I (x, 0)` is a nontrivial knot in `ℝ³`
(not ambient-homeomorphic to the standard planar unit circle). -/
def HasKnottedBoundary (I : ℝ × ℝ → R3) : Prop :=
  ¬ ∃ H : R3 ≃ₜ R3,
    H '' Set.range (fun x : ℝ => I (x, 0)) =
      {p : R3 | p idx0 ^ 2 + p idx1 ^ 2 = 1 ∧ p idx2 = 0}

/-- Admissible aspect ratios for a ruled paper Möbius band with knotted boundary. -/
def AdmitsKnottedPaperMobiusBand (lam : ℝ) : Prop :=
  ∃ I : ℝ × ℝ → R3, IsRuledPaperMobiusBand lam I ∧ HasKnottedBoundary I

/-- The infimum `C_22f` of admissible aspect ratios for knotted-boundary paper Möbius bands. -/
noncomputable def c22f : ℝ :=
  sInf {lam : ℝ | AdmitsKnottedPaperMobiusBand lam}

/-- Certified lower bound `√3`. -/
noncomputable def c22fLower : ℝ := Real.sqrt (Nat.cast 3 : ℝ)

/-- Main theorem: every embedded ruled paper Möbius band has aspect ratio `> √3`,
so `√3` is a strict lower bound for all knotted-boundary paper Möbius bands. -/
theorem c22f_lower_bound :
    (∀ lam : ℝ, ∀ I : ℝ × ℝ → R3,
      IsRuledPaperMobiusBand lam I → c22fLower < lam) ∧
    (∀ lam : ℝ, AdmitsKnottedPaperMobiusBand lam → c22fLower < lam) ∧
    ({lam : ℝ | AdmitsKnottedPaperMobiusBand lam}.Nonempty → c22fLower ≤ c22f) := by
  sorry

end PaperMobiusC22f
