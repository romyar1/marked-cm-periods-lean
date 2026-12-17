import SharedLean.CM.TracePeriods

/-!
# The generator with prescribed trace pairing

In complex uniformizing coordinates the trace-dual vector has
components 2πi divided by the conjugate components of the given vector.
The pairing of integral translates is integral.
-/
noncomputable section
open NumberField Finset Module Complex
open scoped ComplexConjugate Classical Real
namespace SharedLean.CM
variable {E ι : Type*} [Field E] [NumberField E] [Fintype ι]

def traceGenerator (v : ι → ℂ) (i : ι) : ℂ := 2 * (π : ℂ) * I / conj (v i)

theorem trace_of_coordinates {τ : ι → E →ₐ[ℚ] ℂ} (he : Function.Bijective (pairedEmbeddings τ))
    {v : ι → ℂ} (hv : ∀ i, v i ≠ 0) (x : E) :
    (∑ i, (traceGenerator v i * conj (τ i x * v i)).im) / π = (Algebra.trace ℚ E x : ℝ) := by
  have ht : (Algebra.trace ℚ E x : ℂ) = (∑ i, τ i x) + ∑ i, conj (τ i x) := by
    change algebraMap ℚ ℂ (Algebra.trace ℚ E x) = _
    rw [trace_eq_sum_embeddings ℂ,
      ← Equiv.sum_comp (Equiv.ofBijective _ he) (fun ρ : E →ₐ[ℚ] ℂ => ρ x), Fintype.sum_sum_type]
    rfl
  have hr := congrArg Complex.re ht
  simp only [ratCast_re, add_re, re_sum, conj_re] at hr
  have hm (i : ι) : (traceGenerator v i * conj (τ i x * v i)).im = 2 * π * (τ i x).re := by
    rw [traceGenerator, map_mul, mul_comm (conj (τ i x)), ← mul_assoc,
      div_mul_cancel₀ _ (by simpa using hv i)]
    simp
  simp_rw [hm]
  rw [← mul_sum,hr]
  field_simp
  ring

theorem trace_integral (a : 𝓞 E) : ∃ n : ℤ, (n : ℝ) = (Algebra.trace ℚ E (a : E) : ℝ) := by
  have h : IsIntegral ℤ (Algebra.trace ℚ E (a : E)) := Algebra.isIntegral_trace a.2
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨n,by rw [← hn]; simp⟩

end SharedLean.CM
