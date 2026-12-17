import ColmezArithmetic.SeparationExitCount

/-!
# The embedding average of actual Frobenius exit counts

The field of matrix coefficients may be any finite normal overfield
of the fixed splitting field. At an embedding of this larger field, the
prime used below is the centre of its actual p-adic norm.
-/

noncomputable section
open New NumberField Finset
open scoped Classical Pointwise
namespace Colmez
local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
variable {E K M : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field M] [NumberField M] {p : Nat.Primes}
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)

theorem padic_place_liesOver (ι : K →+* PadicAlgCl p.val) :
    (placeOfEmb ι).asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
  have h := Nat.prime_iff_prime_int.mp p.property
  have hm := (Ideal.isPrime_span_singleton_of_prime h).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp h.ne_zero)
  refine ⟨hm.eq_of_le (Ideal.IsPrime.under ℤ (placeOfEmb ι).asIdeal).ne_top ?_⟩
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
  simp

variable [IsGalois ℚ K]

theorem PrimeLift.exists_conjugator (v : PrimeLift K p.val) (ι : K →+* PadicAlgCl p.val) :
    ∃ s : G, s • v.ideal = (placeOfEmb ι).asIdeal := by
  have := v.over
  have := v.prime
  have := padic_place_liesOver ι
  exact Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p.val : ℤ)}) _ _ G

theorem PrimeLift.exists_padic_embedding (v : PrimeLift K p.val) :
    ∃ ι : K →+* PadicAlgCl p.val, v.ideal = (placeOfEmb ι).asIdeal := by
  let ι := (IsAlgClosed.lift : K →ₐ[ℚ] PadicAlgCl p.val).toRingHom
  obtain ⟨s, hs⟩ := v.exists_conjugator ι
  refine ⟨ι.comp s.toRingHom, Ideal.ext fun x => ?_⟩
  rw [mem_placeOfEmb]
  change x ∈ v.ideal ↔ ‖ι ((s • x : 𝓞 K) : K)‖ < 1
  rw [← mem_placeOfEmb, ← hs, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

/-- Restrict the actual residue count along the chosen inclusion of
the splitting field into the matrix coefficient field. -/
def localFraction (φ : K →ₐ[ℚ] M) (S : Set X) (τ : X)
    (p : Nat.Primes) (ι : M →+* PadicAlgCl p.val) (h : ℕ) : ℝ :=
  residueExit S τ p (ι.comp φ.toRingHom) h

variable [Normal ℚ M]

/-- The field of coefficients may be enlarged, with no assumption on
how many times an embedding of K extends to M. -/
theorem average_localFraction (φ : K →ₐ[ℚ] M) (S : Set X) (τ : X) (p : Nat.Primes) (h : ℕ) :
    (∑ ι, localFraction φ S τ p ι h) / Module.finrank ℚ M =
      (arithmeticData K).beta S τ p.val h := by
  let _ := φ.toAlgebra
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let v := arithmeticLift K p.property
  obtain ⟨ιK, hv⟩ := v.exists_padic_embedding
  have hex : ∃ ι₀ : M →+* PadicAlgCl p.val, ∀ x, ι₀ (φ x) = ιK x := by
    let _ := ιK.toAlgebra
    let σ : M →ₐ[K] PadicAlgCl p.val := IsAlgClosed.lift
    exact ⟨σ.toRingHom, σ.commutes⟩
  obtain ⟨ι₀, h₀⟩ := hex
  rw [← average_embeddingExit (arithmeticData K) S τ p ι₀ h]
  congr 1
  refine sum_congr rfl fun ι _ => ?_
  let s := AlgEquiv.restrictNormalHom (F := ℚ) K (padicConjugators ι₀ ι)
  have hs (x : K) : ι (φ (s x)) = ιK x := by
    have he : φ (s x) = padicConjugators ι₀ ι (φ x) :=
      AlgEquiv.restrictNormal_commutes (padicConjugators ι₀ ι) K x
    rw [he, padicConjugators_apply, h₀]
  have hplace : s • v.ideal = (placeOfEmb (ι.comp φ.toRingHom)).asIdeal := by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hv, mem_placeOfEmb, mem_placeOfEmb]
    change ‖ιK (s⁻¹ (x : K))‖ < 1 ↔ ‖ι (φ (x : K))‖ < 1
    rw [← hs, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  unfold localFraction
  rw [v.residueExit_eq S τ _ s hplace h]
  simp only [embeddingExit, arithmeticData, dite_eq_left p.property]
  rfl

/-- Precisely the positive-exponent averaging field in Arch.System. -/
theorem localFraction_average (φ : K →ₐ[ℚ] M) (S : Set X) (τ : X) :
    ∀ (p : Nat.Primes) (h : ℕ), 0 < h →
      (∑ ι, localFraction φ S τ p ι h) / Module.finrank ℚ M =
        (arithmeticData K).beta S τ p.val h :=
  fun p h _ => average_localFraction φ S τ p h

end Colmez
