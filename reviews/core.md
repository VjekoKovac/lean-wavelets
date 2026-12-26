# Independent AI review of wavelet cores and reconstruction

I found that the wavelet hypotheses supply the initial finite-dimensional field and all the conditions used for reconstruction. The route through complementary projections preserves the dyadic dilation relation at the limiting parameter.

I am an AI reviewer distinct from the agents who implemented the modules reviewed here. I wrote the `Finite*.lean` modules and `Moving.lean`, and refactored a one-scale lemma in `MSF.lean`. Those dependencies are outside the independent portion of my review. This review carries no human endorsement.

## Core, dimension and reconstruction

I compared the arguments in §§2 and 4 of the manuscript with the Lean proofs. I focused on signs of dilations, equality modulo null sets, finiteness of ranks, and completeness of the reconstructed basis.

- **Fourier model.** In `Atoms`, `Covariance` and `Operators`, translation acts before dilation. Plancherel converts the atom into $D^j M_k f$ in frequency coordinates, with reciprocal scale $2^{-j}$ and phase $e^{-2\pi ik\xi}$. Extending the Schwartz calculation by continuity avoids assuming integrability of an arbitrary wavelet.
- **Closed spans.** In `Core`, the negative-scale span is closed by construction. The identity $M_l D^j=D^j M_{2^j l}$ needs an integer index. The proof uses it on the complementary scales $j\ge 0$, where this holds. Parseval leaves exactly the negative scales in the projection energy. The first is $-1$.
- **Range functions.** In `Duality`, the fiber inner product lies in $L^1$. The argument on the circle tests all integer characters, then uses continuous functions and approximation of closed sets to obtain uniqueness. This justifies passing from global modulation orthogonality to fiberwise orthogonality. In `Range` and `Generators`, countability permits simultaneous fiber tests. A strongly measurable family of projections gives a genuine global orthogonal projection through the unitary identification of section spaces.
- **Finiteness and dimension.** In `Averaging` and `Spectral`, the test support lies in a single translated base interval and a single dyadic Shannon annulus. Its dyadic dilates are disjoint, which controls the tail in the averaging argument by the squared norm of the generator. Testing all measurable subsets identifies each diagonal almost everywhere. In `Dimension`, the sum of those diagonals has integral one for wavelets. Its almost-everywhere finiteness permits the trace argument without a uniform dimension bound. Periodicity transfers the dimension identity to the whole line.
- **Passage to infinity.** In `Initial` and `Multiplier`, self-adjointness moves the real multiplier across the inner product. The periodic cosine factor is nonzero almost everywhere, so scalar cancellation is valid on those fibers. It needs no uniformly bounded inverse. In `Limit`, domination by the squared norm of a fixed section allows passage to limiting projection norms. Equality of those norms suffices to identify their zero sets.
- **Both limit tests.** In `Intersection`, the positive dilates of a unit-fiber test vector still have unit fibers, with coordinates bounded by $2^{-n/2}$. Weak convergence suffices because the projections have finite rank pointwise. In `Reconstruction`, the intersection test $D^n x\in K$ for every $n\ge 0$ identifies the negative-scale core with $K$. The density test $D^{-n}x\in K^\perp$ for every $n\ge 0$ forces any vector orthogonal to the entire system to vanish. These signs agree with the two limits at lines 440–445 of the manuscript.
- **One-dimensional detail.** The proof constructs the additional line directly. The `Splitting.step` equivalence tests orthogonality to the dilated core against orthogonality to both the original core and all detail modulations. The independent reverse-direction check below verifies this condition for every basis in the initial Fourier model. The extra integral and consistency checks test the exponent shift in the definition of dimension against lines 454–462 of the manuscript.

## Assembly of the path

In `Deformation`, both nested fields are projectable, including at infinity. The finite dilation identity passes to the limit along integers. The vector in the extra line then gives the splitting for every path parameter. Reconstruction proves wavelet membership at each parameter before the endpoint support is used to infer the MSF property. The rank comparison applies to both actual cores. Thus the deformation joins each input to an MSF wavelet in its own dimension class.

In `Solution`, Theorem 1 picks a known MSF wavelet, joins it within the MSF class to the deformation endpoint of an arbitrary wavelet, then reverses that deformation. Theorem 2 uses the occurrence hypothesis to obtain the first wavelet. Almost-everywhere transitivity places both deformations inside the prescribed class. Their endpoints are then joined by `msf_fixed_join`, and the second deformation is reversed. At each time the a.e. statement concerns the whole real line.

**Clarity.** The short proof in `Solution` makes the two uses of MSF connectivity easy to separate. When reading `Reconstruction`, the helpful convention is that $D$ already acts in frequency variables, and `M` represents a translation in the original time variable. In `Splitting`, the field named `onb` provides orthonormality at one scale. Completeness of the full affine system is established later by `reconstruct`.

## Independent Lean checks

Using Lean 4.35.0 and the project build available during review, I ran `lake env lean ../CoreAudit.lean` from the repository root on the following temporary file. The last two tests extract arbitrary-pair paths with the required membership and a.e. statements from the final results. The command exited successfully. These auxiliary checks are separate from the proof dependencies of the two targets.

<details>
<summary>Exact contents of the temporary CoreAudit.lean</summary>

```lean
module
public import Solution

@[expose] public section
open FourierTransform Wavelets MeasureTheory Submodule Filter Set
open scoped FourierTransform ENNReal InnerProductSpace

namespace WaveletCoreReview

theorem checkSplitting (f : H) (h : BasisFor f) : Splitting (core f) f := by
  refine ⟨(modulation_onb f).mpr h.norm_one, ?_, ?_⟩
  · intro k
    simpa only [system_eq, D_zero] using
      h.high_perp (i := (0,k)) (show (0:ℤ) ≤ 0 from le_rfl)
  · intro g
    rw [← D_perp_core, D_cancel', below_perp]
    constructor
    · intro hg
      exact ⟨(below_perp _ _ _).mpr (fun i hi => hg i (hi.trans zero_lt_one)), fun k => by
        simpa only [system_eq,D_zero] using hg (0,k) zero_lt_one⟩
    · rintro ⟨hg,hk⟩ ⟨j,k⟩ hj
      change j < 1 at hj
      by_cases hj' : j = 0
      · subst j
        rw [system_eq,D_zero,hk]
      exact (below_perp _ _ _).mp hg (j,k) (show j < 0 by omega)

theorem checkIntegral (ψ : H) (h : ψ ∈ W) :
    (∫⁻ ξ, dimension ψ ξ ∂Fiber.base) = 1 := by
  have he := dimension_integral (𝓕 ψ)
  rw [fourierInv_fourier_eq] at he
  have hn := ((mem_W_iff ψ).mp h).onb.norm_eq_one (0,0)
  rw [system_eq,D_zero,M_zero] at hn
  rw [he, ← ofReal_norm, hn, ENNReal.ofReal_one, one_pow]

theorem checkConsistency (ψ : H) (h : ψ ∈ W) :
    ∀ᵐ ξ ∂volume,
      dimension ψ (ξ/2) + dimension ψ ((ξ+1)/2) = dimension ψ ξ + 1 := by
  let f := (𝓕 ψ : H)
  have he (ξ : ℝ) : dimension ψ ξ = ∑' k : ℤ, spectralSum f (ξ+k) := by
    simpa [f] using dimension_as_sum f ξ
  have hs (x : ℝ) : spectralSum f (x/2) = ‖f x‖ₑ ^ 2 + spectralSum f x := by
    unfold spectralSum
    rw [tsum_eq_zero_add' ENNReal.summable, zero_add, pow_one, mul_div_cancel₀ _ (by norm_num)]
    congr 1
    refine tsum_congr fun j => ?_
    rw [pow_succ (2:ℝ) (j+1), mul_assoc, mul_div_cancel₀ _ (by norm_num)]
  let e : ℤ ⊕ ℤ → ℤ := Sum.elim (fun k => 2*k) (fun k => 2*k+1)
  have hb : Function.Bijective e := by
    constructor
    · rintro (i|i) (j|j) <;> simp [e] <;> omega
    · intro k
      rcases le_or_gt (k % 2) 0 with hk|hk
      · exact ⟨Sum.inl (k/2), by change 2*(k/2) = k; omega⟩
      · exact ⟨Sum.inr (k/2), by change 2*(k/2)+1 = k; omega⟩
  apply Fiber.ae_cell_iff.mpr
  filter_upwards [((mem_W_iff ψ).mp h).norm_one,Fiber.fiberize_apply f] with x hx hf
  intro l
  let ξ := x + l
  have hn : (∑' k : ℤ, ‖f (ξ+k)‖ₑ ^ 2) = 1 := by
    rw [show (∑' k : ℤ, ‖f (ξ+k)‖ₑ ^ 2) = ∑' k : ℤ, ‖f (x+k)‖ₑ ^ 2 from
      Exchange.per_periodic (fun x => ‖f x‖ₑ ^ 2) x l]
    simp_rw [← hf]
    rw [← Fiber.enorm_sq, ← ofReal_norm, show ‖Fiber.fiberize f x‖ = 1 from hx,
      ENNReal.ofReal_one, one_pow]
  rw [he, he, he]
  calc
    _ = ∑' k : ℤ, spectralSum f ((ξ + k)/2) := by
      rw [← (Equiv.ofBijective e hb).tsum_eq (fun k : ℤ => spectralSum f ((ξ + k)/2)), Summable.tsum_sum ENNReal.summable ENNReal.summable]
      congr 1
      · refine tsum_congr fun k => ?_
        change spectralSum f (ξ/2+k) = spectralSum f ((ξ + ((2*k:ℤ):ℝ))/2)
        push_cast
        ring_nf
      · refine tsum_congr fun k => ?_
        change spectralSum f ((ξ+1)/2+k) = spectralSum f ((ξ + ((2*k+1:ℤ):ℝ))/2)
        push_cast
        ring_nf
    _ = _ := by simp_rw [hs]; rw [ENNReal.tsum_add, hn, add_comm]

#print axioms checkSplitting
#print axioms checkIntegral
#print axioms checkConsistency
theorem checkPair {ψ φ : H} (hψ : ψ ∈ W) (hφ : φ ∈ W) :
    ∃ γ : Path ψ φ, ∀ t, γ t ∈ W :=
  connectivity.joinedIn _ hψ _ hφ

theorem checkFixedPair {ψ φ : H} (hψ : ψ ∈ W) (hφ : φ ∈ W)
    (he : dimension ψ =ᵐ[volume] dimension φ) :
    ∃ γ : Path ψ φ, ∀ t, γ t ∈ W ∧ dimension (γ t) =ᵐ[volume] dimension ψ := by
  have hp : ψ ∈ Wd (dimension ψ) := ⟨hψ, EventuallyEq.rfl⟩
  have hq : φ ∈ Wd (dimension ψ) := ⟨hφ, he.symm⟩
  exact (fixed_dimension_connectivity _ ⟨ψ,hp⟩).joinedIn _ hp _ hq

#print axioms checkPair
#print axioms checkFixedPair
end WaveletCoreReview

#print axioms Wavelets.mem_W_iff
#print axioms Wavelets.BasisFor.projected_energy
#print axioms Wavelets.BasisFor.core_range
#print axioms Wavelets.projection_dimension
#print axioms Wavelets.BasisFor.realization
#print axioms Wavelets.Realizes.finite_step
#print axioms Wavelets.dilation_limit
#print axioms Wavelets.intersection
#print axioms Wavelets.Splitting.reconstruct
#print axioms Wavelets.equal_dimension
#print axioms Wavelets.deformation
#print axioms Wavelets.connectivity
#print axioms Wavelets.fixed_dimension_connectivity
```

</details>

The command printed the following reports.

```text
'WaveletCoreReview.checkSplitting' depends on axioms: [propext, Classical.choice, Quot.sound]
'WaveletCoreReview.checkIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
'WaveletCoreReview.checkConsistency' depends on axioms: [propext, Classical.choice, Quot.sound]
'WaveletCoreReview.checkPair' depends on axioms: [propext, Classical.choice, Quot.sound]
'WaveletCoreReview.checkFixedPair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.mem_W_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.BasisFor.projected_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.BasisFor.core_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.projection_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.BasisFor.realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Realizes.finite_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.dilation_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Splitting.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.equal_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.deformation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.connectivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.fixed_dimension_connectivity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These reports concern the displayed declarations at review time. This review does not certify the comparator run, remote CI, or a fresh build of the final Git commit. It also leaves ancillary results such as the paper's separate smoothness remark outside its scope.
