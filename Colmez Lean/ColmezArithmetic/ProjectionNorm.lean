import ColmezArithmetic.LabelDegree

/-!
# Norms of the quotient ideals

The norm of the Hodge projection is independent of the transport of
the labels. Thus the previously computed average over transported
marks can be interpreted as the norm of one fixed ideal.
-/
noncomputable section
open Finset NumberField SharedLean.CM New.Colmez Module UniqueFactorizationMonoid
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)
local notation "τ𝓞" => (integralLabel (E := E) (K := K))

theorem integralLabel_injective : Function.Injective τ𝓞 := by
  intro τ ρ h
  have he : τ.toRingHom = ρ.toRingHom :=
    IsFractionRing.ringHom_ext (A := 𝓞 E) fun a =>
      congrArg (fun u : 𝓞 K => (u : K)) (RingHom.congr_fun h a)
  exact AlgHom.ext fun x => RingHom.congr_fun he x

theorem diff_norm_transport (g : G) (τ ρ : X) :
    (diffIdeal (integralLabel (g • τ)) (integralLabel (g • ρ))).absNorm =
      (diffIdeal (integralLabel τ) (integralLabel ρ)).absNorm := by
  let e := MulSemiringAction.toRingEquiv G (𝓞 K) g
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  symm
  refine Nat.card_congr (Ideal.quotientEquiv _ _ e ?_).toEquiv
  rw [diffIdeal, diffIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext a
  rw [Function.comp_apply, map_sub]
  rfl

theorem differentSum_ideal {I : Ideal (𝓞 K)} (hle : differentIdeal ℤ (𝓞 K) ≤ I) :
    differentSum K (fun P => multiplicity P I) =
      ((Real.log (I.absNorm : ℝ) / finrank ℚ K : ℝ) : ℂ) := by
  have hi : I ≠ ⊥ := fun e => differentIdeal_ne_bot (le_bot_iff.mp (e ▸ hle))
  have hs : (normalizedFactors I).toFinset ⊆ differentSupport K := by
    intro P hP
    obtain ⟨hP, hd⟩ := (Ideal.mem_normalizedFactors_iff hi).mp (Multiset.mem_toFinset.mp hP)
    exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff differentIdeal_ne_bot).mpr
      ⟨hP, hle.trans hd⟩)
  rw [differentSum, log_norm_factorization hi, sum_div]
  push_cast
  symm
  refine sum_subset hs fun P hP he => ?_
  have hn : ¬ P ∣ I := by
    intro hd
    apply he
    exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hi).mpr
      ⟨Ideal.isPrime_of_prime (prime_of_mem_differentSupport hP), Ideal.dvd_iff_le.mp hd⟩)
  rw [multiplicity_eq_zero_of_not_dvd hn, Nat.cast_zero, zero_mul, zero_div]

theorem differentSum_avg {ι : Type} [Fintype ι] (b : ℂ) (f : ι → Ideal (𝓞 K) → ℂ) :
    differentSum K (fun P => b * ∑ i, f i P) = b * ∑ i, differentSum K (f i) := by
  unfold differentSum
  simp only [mul_assoc, sum_mul, mul_div_assoc, sum_div]
  rw [← mul_sum, sum_comm]

variable [IsGalois ℚ K]

theorem label_product (τ : X) (s : Finset X) (hs : τ ∉ s) :
    eigenIdeal τ𝓞 τ s = ∏ ρ ∈ s, diffIdeal (integralLabel τ) (integralLabel ρ) := by
  let _ := integer_aut_faithful K
  have hm := integer_full_product K
  rw [fiber_projection hm _ _ hs, subset_projection _ actionFamily_injective _ hm _ (by simp [hs])]
  simp only [actionFamily_difference]
  rw [← prod_fiberwise_eq_prod_filter univ s (fun g : G => g • τ)]
  refine prod_congr rfl fun ρ hρ => ?_
  rw [diffIdeal_comm, difference_over_fiber hm τ ρ (fun h => hs (h ▸ hρ))]

theorem different_le_label (τ : X) (s : Finset X) (hs : τ ∉ s) :
    differentIdeal ℤ (𝓞 K) ≤ eigenIdeal τ𝓞 τ s := by
  rw [fiber_projection (integer_full_product K) _ _ hs, ← full_axis_eq_different]
  rintro _ ⟨v, hv, rfl, hz⟩
  refine ⟨v, hv, rfl, fun g hg => hz g (mem_erase.mpr ⟨?_, mem_univ _⟩)⟩
  intro e
  subst g
  exact hs (by simpa using (mem_filter.mp hg).2)

theorem hodge_norm_transport {S : Set X} {τ : X} (ht : τ ∈ S) (s : G) :
    (hodgeProjection S τ s).absNorm = (hodgeProjection S τ 1).absNorm := by
  unfold hodgeProjection
  simp only [inv_one, one_smul]
  rw [label_product _ _ (by simp [ht]), label_product _ _ (by simp [ht]), map_prod, map_prod]
  refine prod_bij (fun ρ _ => s • ρ) (fun ρ h => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp h).2⟩) (fun _ _ _ _ h => (MulAction.toPerm s).injective h) ?_ ?_
  · intro ρ h
    exact ⟨s⁻¹ • ρ, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp h).2⟩, smul_inv_smul _ _⟩
  · intro ρ _
    simpa only [smul_inv_smul] using (diff_norm_transport s (s⁻¹ • τ) ρ).symm

theorem projection_norm {S : Set X} {τ : X} (ht : τ ∈ S) :
    ((Real.log ((hodgeProjection S τ 1).absNorm : ℝ) / finrank ℚ K : ℝ) : ℂ) =
      conductor K (marked S τ) := by
  have hn (s : G) := differentSum_ideal (different_le_label (s⁻¹ • τ)
    (univ.filter fun ρ => s • ρ ∉ S) (by simp [ht]))
  have he (s : G) : differentSum K (fun P => multiplicity P (hodgeProjection S τ s)) =
      ((Real.log ((hodgeProjection S τ 1).absNorm : ℝ) / finrank ℚ K : ℝ) : ℂ) := by
    rw [← hodge_norm_transport ht s]
    exact hn s
  rw [← projectionDegree_eq ht, projectionDegree, differentSum_avg _
    (fun (s : G) P => (multiplicity P (hodgeProjection S τ s) : ℂ))]
  simp only [he, sum_const, card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (show (Fintype.card G : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]

end Colmez
