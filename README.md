# Ruled Paper Möbius Band Aspect Ratio `> √3` (Conditional Lower Bound for `C_22f`)

Lean 4.36.0 formalization of the core argument of Richard E. Schwartz's theorem (*Annals of Mathematics* 201, 2025), taking the bend structure as a hypothesis: every embedded flat ruled paper Möbius band in `ℝ³` has aspect ratio strictly greater than `√3`, and hence `√3 ≤ C_22f` whenever the knotted-boundary class is nonempty. This package formalizes the existing catalog lower bound `√3*` (`[S2025-22f]`) and does **not** improve it.

## Mathematical Statement

For a flat Möbius band `M_λ = ([0, λ] × [0, 1]) / ((0, y) ~ (λ, 1 - y))` of width `1` and aspect ratio `λ > 0`, `IsRuledPaperMobiusBand lam I` models an embedded paper Möbius band following Schwartz (§2.1): an injective, distance-nonincreasing map `I : M_λ → ℝ³` with a continuous family of disjoint straight pre-bends mapped isometrically onto straight segments in `ℝ³`. No concrete instance of `IsRuledPaperMobiusBand` or knotted-boundary band is constructed in this package.

The theorem `PaperMobiusC22f.c22f_lower_bound` proves:

1. Every embedded ruled paper Möbius band satisfies `√3 < λ`.
2. Every admissible knotted-boundary paper Möbius band satisfies `√3 < λ`.
3. Whenever the admissible knotted-boundary set is nonempty, `√3 ≤ c22f`.

Note: `HasKnottedBoundary` is unused in the proof (the inequality `√3 < λ` holds for every band satisfying `IsRuledPaperMobiusBand`), and nonemptiness of the knotted-boundary class is cited from the literature rather than constructed in Lean.

On `teorth/optimizationproblems` (`constants/22f.md`), a stronger unrefereed computer-assisted lower bound `103/50 = 2.060*` (`[Sch2026-22f]`) is recorded for knotted-boundary bands.

## Proof Structure

- `Challenge.lean`: Definitions (`R3`, `eucDist`, `MobiusEquiv`, `IsRuledPaperMobiusBand`, `HasKnottedBoundary`, `AdmitsKnottedPaperMobiusBand`, `c22f`, `c22fLower`) and target theorem `PaperMobiusC22f.c22f_lower_bound` (one placeholder `sorry` for Comparator).
- `C22f/Defs.lean`: Matching definitions imported by the proof modules.
- `C22f/WindingZero.lean`: Elementary discrete angle-sum winding-number proof that any continuous complex map on the bend-pair cylinder satisfying `F(x, 0) = 1`, `F(x, 1) = -1`, and `F(x + d, 1 - d) = -F(x, d)` vanishes at some interior `(x, d) ∈ [0, 1] × (0, 1)`.
- `C22f/TPatternAndLowerBound.lean`: Strict monotonicity of bend endpoints, existence of an embedded orthogonal coplanar T-pattern, the 3D triangle bound, and the trapezoid boundary-arc inequality yielding `√3 < λ`.
- `Solution.lean`: Closes `PaperMobiusC22f.c22f_lower_bound` with zero `sorry`.

## References

- `[S2025-22f]` R. E. Schwartz, *The optimal paper Moebius band*, Ann. of Math. **201** (2025), 291–305, `doi:10.4007/annals.2025.201.1.5`.
- `[BS2023-22f]` B. E. Brown and R. E. Schwartz, *The Crisscross and the Cup: Two Short 3-Twist Paper Moebius Bands*, `arXiv:2310.10000` (2023).
- `[Sch2026-22f]` A. A. Schoen, *Shortest knotted paper Möbius band: proof notes and verification programs*, GitHub (2026). <https://github.com/andrewaschoen/optimization-constants-certificates/tree/917ca595a831d340be58dbabdc8822931bb92750/22f>

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

## License

MIT License. Copyright (c) 2026 G. Du. See [LICENSE](LICENSE).
