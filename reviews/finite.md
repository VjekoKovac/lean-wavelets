# Independent AI review of the finite-dimensional deformation

The deformation of a single fiber and its measurable realization in §4 give the continuity, constant rank and endpoint properties needed for the two connectivity results. I found no extra bound on the number of coordinates, the rank as a function of frequency, or the rate of convergence to the endpoint.

This review covers the `Finite*.lean` modules and the interface `move_detail` in `Moving.lean`. I am a separate AI agent from their authors. I contributed other modules, including the phase lift, the general-to-fixed dimension reduction for tiles, one-scale Fourier completeness, duality, the intersection argument and the dilation limit. Some downstream arguments use those modules. This review carries no human endorsement.

## Checks against §§3–4 of the manuscript

- **Coordinates and rank.** `FinitePivot` takes an enumeration of all integer coordinates. The index zero is the first position in this enumeration. Inspecting the first active column in a finite relation proves independence. Restricting to pivot coordinates gives an injection and the reverse dimension inequality. The proof covers rank zero. In `FiniteTrace`, finite rank follows from a finite sum of projection diagonals, using nonnegative sums over a Hilbert basis before finiteness is known.
- **Moving projections.** `FiniteProjection` proves continuity by adjoining a column and adding the orthogonal projection onto its residual. Linear independence of the limiting basis makes each limiting residual nonzero. This argument justifies operator-norm continuity without the quantitative singular-value estimate in §3. `FiniteFlow` uses a summable majorant for the squared coordinate differences, including at the infinite endpoint. `FiniteDiagonal` gives rank preservation at finite times by injectivity and at infinity by the pivot count.
- **Endpoint phase.** The line alone would leave the phase undetermined. In `FiniteSection`, a triangular representative $v+c u$ at the extra pivot has $v\in J$ and $c\ne0$. Taking the residual removes the contribution of $v$. Dividing by the positive pivot weight and multiplying by $c^{-1}$ gives the limit $c^{-1}e_p$ before normalization. The limiting phase is therefore $c^{-1}/|c^{-1}|$. At time zero a unit vector orthogonal to the core remains unchanged. `move_detail` identifies the limiting extra line by uniqueness of the vector limit.
- **Symbol and domain.** `FiniteSinc` proves the absolute-sinc identity $h(2\xi)=|\cos(\pi\xi)|h(\xi)$, the bound $0\le h\le1$ and the strict orders $0,-1,1,\dots$ and $0,1,-1,\dots$ with the correct signs of $\xi$. `FiniteIsometry` decomposes Lebesgue measure using all translates of $[-1/2,1/2)$. It excludes $0$ and $-1/2$ only on a null set. The map `fiberize` acts on the Fourier side. Synthesis also applies inverse Plancherel.
- **Measurability and continuity in the norm.** `FiniteData` extends the initial data on a common measurable exceptional set. `FiniteField` constructs projections from increasing finite prefixes of measurable generators. A zero residual adds the zero projection. This avoids any assumption that triangular bases can be chosen measurably. The endpoint section is a limit of measurable sections. `FinitePath` uses the uniform bound $4$ for the squared difference of two unit vectors and reparametrizes by $s/(1-s)$, with time infinity at $s=1$.
- **Density and the MSF endpoint.** `FiniteDensity` uses a direct estimate in place of a pointwise spectral limit. After sufficient contraction a compactly supported approximant has only its central coordinate. The moving space can match that coordinate of each original core vector at no increase in norm, even at infinity. The resulting error estimate forces the orthogonal complement of the dilates to vanish. In `FiniteMSF` the terminal section gives one representative per translation class. For an endpoint already proved to be a wavelet, cross-scale orthogonality rules out dyadic overlap and completeness rules out a positive-measure uncovered set. The need to prove wavelet membership separately is explicit in `signal_msf`.

The module introductions explain the alternative arguments and the numbering convention. I did not check the optional Schwartz-function remark or formalize the separate quantitative basis-gap estimate. Neither is required by the two introductory targets.

## Independent Lean checks

I ran `lake env lean ../AuditFinitePhase.lean` from the repository root with Lean 4.35.0. The following temporary test combines the per-fiber results, including the phase, checks the conditional synthesis conclusion and queries nine axiom reports.

```lean
import Wavelets.FiniteDensity
import Wavelets.FiniteMSF
import Wavelets.FiniteTrace
namespace Wavelets.Fiber
open Filter Topology Submodule Module MeasureTheory
open scoped ENNReal NNReal InnerProductSpace FourierTransform unitInterval
example (order : ℕ ≃ ℤ) (w : Weights order) (J : Submodule ℂ H) [FiniteDimensional ℂ J]
    (u : H) (hu : ‖u‖ = 1) (ho : u ∈ Jᗮ) :
    (∀ t, finrank ℂ (w.deform J t) = finrank ℂ J) ∧
    finrank ℂ (terminal order J) = finrank ℂ J ∧
    Continuous (fun t => (w.deform J t).starProjection) ∧
    Tendsto (fun t => (w.deform J t).starProjection) atTop (𝓝 (terminal order J).starProjection) ∧
    w.unitSection J u 0 = u ∧ Continuous (w.unitSection J u) ∧
    ∃ (p : ℕ) (ω : ℂ), pivots order (J ⊔ ℂ ∙ u) \ pivots order J = {p} ∧ ‖ω‖ = 1 ∧
      Tendsto (w.unitSection J u) atTop (𝓝 (ω • axis (order p))) := by
  have hn : u ∉ J := by
    intro hm
    have hz := Submodule.disjoint_def.mp J.orthogonal_disjoint _ hm ho
    simp [hz] at hu
  exact ⟨w.finrank_deform J, finrank_terminal order J, w.continuous_projection J, w.projection_limit J,
    w.unitSection_zero J ho hu, w.continuous_section J hn, w.section_limit J hn⟩
example (D : Field ℝ) (ψ : Wavelets.H)
    (h : ∀ᵐ ξ ∂base, ∀ k : ℤ, (𝓕 ψ : Wavelets.H) (ξ + k) = D.u ξ k)
    (he : D.signal 1 ∈ W) :
    Continuous D.signal ∧ D.signal 0 = ψ ∧ D.signal 1 ∈ MSF :=
  ⟨D.continuous_signal, D.signal_start h, D.signal_msf he⟩
#print axioms triangular_basis
#print axioms Weights.projection_limit
#print axioms Weights.section_limit
#print axioms Field.of_ae
#print axioms Field.continuous_signal
#print axioms Field.signal_msf
#print axioms Field.measurable_vector
#print axioms density
#print axioms trace_rank
end Wavelets.Fiber
```

```text
'Wavelets.Fiber.triangular_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Fiber.Weights.projection_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Fiber.Weights.section_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Fiber.Field.of_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Fiber.Field.continuous_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Fiber.Field.signal_msf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Fiber.Field.measurable_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Fiber.density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Fiber.trace_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The command exited with status 0. These reports cover the declarations listed above. The final theorem comparison is a separate check.
