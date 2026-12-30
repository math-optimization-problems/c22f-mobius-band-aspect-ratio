module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.Real.Lemmas


@[expose] public section

namespace PaperMobiusC22f

abbrev R3 := Fin 3 → ℝ

theorem lt_three_zero : 0 < 3 := Nat.zero_lt_succ 2
theorem lt_three_one : 1 < 3 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
theorem lt_three_two : 2 < 3 := Nat.lt_succ_self 2

def idx0 : Fin 3 := ⟨0, lt_three_zero⟩
def idx1 : Fin 3 := ⟨1, lt_three_one⟩
def idx2 : Fin 3 := ⟨2, lt_three_two⟩

noncomputable def eucDist (p q : R3) : ℝ :=
  Real.sqrt ((p idx0 - q idx0) ^ 2 + (p idx1 - q idx1) ^ 2 + (p idx2 - q idx2) ^ 2)

def MobiusEquiv (lam : ℝ) (p q : ℝ × ℝ) : Prop :=
  ∃ m : ℤ,
    (q.1 = p.1 + ((m + m : ℤ) : ℝ) * lam ∧ q.2 = p.2) ∨
    (q.1 = p.1 + ((m + m + 1 : ℤ) : ℝ) * lam ∧ q.2 = 1 - p.2)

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

def HasKnottedBoundary (I : ℝ × ℝ → R3) : Prop :=
  ¬ ∃ H : R3 ≃ₜ R3,
    H '' Set.range (fun x : ℝ => I (x, 0)) =
      {p : R3 | p idx0 ^ 2 + p idx1 ^ 2 = 1 ∧ p idx2 = 0}

def AdmitsKnottedPaperMobiusBand (lam : ℝ) : Prop :=
  ∃ I : ℝ × ℝ → R3, IsRuledPaperMobiusBand lam I ∧ HasKnottedBoundary I

noncomputable def c22f : ℝ :=
  sInf {lam : ℝ | AdmitsKnottedPaperMobiusBand lam}

noncomputable def c22fLower : ℝ := Real.sqrt (Nat.cast 3 : ℝ)

end PaperMobiusC22f
