import ColmezArithmetic.SeparationExtension

/-!
# The fixed bottom field of §3

The field, CM type, integral imaginary element, and modulus are all
constructed from the original CM type. The modulus has exactly the
prescribed prime support. Its different divisibility is stated for
every cyclotomic stage of order divisible by the modulus.
-/

noncomputable section
open NumberField New
open scoped Classical
namespace Colmez

variable {K H F : Type} [Field K] [CMType K] [Field H] [CMType H] [Field F] [CMType F]

theorem TypeExtends.lift_mark {j : K →+* F} (h : TypeExtends j) (w : InfinitePlace K) :
    ∃ v : InfinitePlace F, (Φ v).comp j = Φ w := by
  let := j.toAlgebra
  obtain ⟨v, hv⟩ := InfinitePlace.comap_surjective (k := K) (K := F) w
  exact ⟨v, (h.chosen v).trans (congrArg Φ hv)⟩

/-- Prime divisors of the four integers specified in the separation lemma. -/
def bottomSupport (r : 𝓞 F) : ℕ :=
  5040 * 11 * (discr F).natAbs * (Algebra.norm ℤ r).natAbs

theorem bottomSupport_pos {r : 𝓞 F} (hr : r ≠ 0) : 0 < bottomSupport r := by
  have h₁ := Int.natAbs_pos.mpr (discr_ne_zero F)
  have h₂ := Int.natAbs_pos.mpr (mt Algebra.norm_eq_zero_iff.mp hr)
  unfold bottomSupport
  positivity

/-- The full fixed bottom-field data. A particular extension of any
original mark may be taken using `TypeExtends.lift_mark`. -/
structure BottomData (K F : Type) [Field K] [CMType K] [Field F] [CMType F] where
  embedding : K →+* F
  induced : TypeExtends embedding
  i : F
  gaussian : i ^ 2 = -1
  r : 𝓞 F
  imaginary : star r = -r
  positive : ∀ v : InfinitePlace F, 0 < (Φ v (r : F)).im
  odd : (2 : 𝓞 F) ∣ r - 1
  Q₀ : ℕ
  modulus_pos : 0 < Q₀
  support : ∀ p : ℕ, p.Prime → (p ∣ Q₀ ↔ p ∣ bottomSupport r)
  separated : ∀ p : ℕ, p.Prime → p ∣ Q₀ → Separated F p
  factorial : 5040 ∣ Q₀
  level : 18480 ∣ Q₀
  abelian : abelianConductor F ∣ Q₀
  different : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} F E], Q₀ ∣ n →
      Ideal.span {algebraMap (𝓞 F) (𝓞 E) r} ∣ differentIdeal ℤ (𝓞 E)

private theorem bottom_modulus (j : K →+* F) (hj : TypeExtends j)
    (i : F) (hi : i ^ 2 = -1) (r : 𝓞 F) (hr : star r = -r)
    (hpos : ∀ v : InfinitePlace F, 0 < (Φ v (r : F)).im)
    (hodd : (2 : 𝓞 F) ∣ r - 1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ bottomSupport r → Separated F p) :
    Nonempty (BottomData K F) := by
  have hr0 : r ≠ 0 := by
    intro e
    have h := hpos (Classical.choice inferInstance)
    simp [e] at h
  let q := bottomSupport r ^ 2 * abelianConductor F
  have hdiv : bottomSupport r ∣ q :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have hsupport (p : ℕ) (hp : p.Prime) : p ∣ q ↔ p ∣ bottomSupport r := by
    refine ⟨fun hd => ?_, fun hd => hd.trans hdiv⟩
    rcases hp.dvd_mul.mp hd with h | h
    · exact hp.dvd_of_dvd_pow h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (abelianConductor_support F hp h) _) _
  have hlevel : 5040 * 11 ∣ q :=
    ((dvd_mul_right _ (discr F).natAbs).trans (dvd_mul_right _ (Algebra.norm ℤ r).natAbs)).trans
      hdiv
  refine ⟨⟨j, hj, i, hi, r, hr, hpos, hodd, q,
    Nat.mul_pos (pow_pos (bottomSupport_pos hr0) _) (abelianConductor_pos F), hsupport,
    fun p hp h => hs p hp ((hsupport p hp).mp h), (dvd_mul_right _ _).trans hlevel,
    (by decide : 18480 ∣ 5040 * 11).trans hlevel, dvd_mul_left _ _, ?_⟩⟩
  intro E _ _ _ n _ _ hd
  apply stage_different_divisible F E r (q := n)
  exact (pow_dvd_pow_of_dvd (dvd_mul_left (Algebra.norm ℤ r).natAbs
    (5040 * 11 * (discr F).natAbs)) 2).trans ((dvd_mul_right _ _).trans hd)

theorem norm_map_integer (H F : Type) [Field H] [NumberField H] [Field F] [NumberField F]
    [Algebra H F] (r : 𝓞 H) :
    Algebra.norm ℤ (algebraMap (𝓞 H) (𝓞 F) r) = Algebra.norm ℤ r ^ Module.finrank H F := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Int.cast_pow, Algebra.coe_norm_int]
  change Algebra.norm ℚ (algebraMap H F (r : H)) = _
  rw [← Algebra.norm_norm (S := H), Algebra.norm_algebraMap, map_pow]

private theorem bottom_support_step [Algebra H F] {d p : ℕ} (hd : d.Prime)
    (z : F) (hz : z ^ 2 = -(d : F)) (hg : Algebra.adjoin H {z} = ⊤)
    (r : 𝓞 H) (hp : p.Prime) (h : p ∣ bottomSupport (algebraMap (𝓞 H) (𝓞 F) r)) :
    p = d ∨ p ∣ bottomSupport r := by
  let w : 𝓞 F := ⟨z, IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hz]; exact (isIntegral_natCast d).neg)⟩
  have hw : w ^ 2 = -(d : 𝓞 F) := RingOfIntegers.ext hz
  rw [bottomSupport, norm_map_integer, Int.natAbs_pow, hp.dvd_mul, hp.dvd_mul] at h
  rw [bottomSupport, hp.dvd_mul, hp.dvd_mul]
  rcases h with (h | h) | h
  · exact .inr (.inl (.inl h))
  · rcases quadratic_step_ramification H F w hw hg hp h with h | h
    · exact .inr (.inl (.inr h))
    rcases hp.dvd_mul.mp h with h | h
    · exact .inr (.inl (.inl (h.trans (by decide))))
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp hd).mp h)
  · exact .inr (.inr (hp.dvd_of_dvd_pow h))

/-- The separation lemma, including its field-existence assertion,
without any input beyond the original CM field and type. -/
theorem exists_bottom_data (K : Type) [Field K] [CMType K] :
    ∃ (F : Type) (_ : Field F) (_ : CMType F), Nonempty (BottomData K F) := by
  obtain ⟨H, _, _, j, hj, i, w, hi, hw⟩ := exists_initial_cm_extension K
  obtain ⟨r, hr, hpos, hodd⟩ := exists_bottom_imaginary hw
  have hr0 : r ≠ 0 := by
    intro e
    have h := hpos (Classical.choice inferInstance)
    simp [e] at h
  let S := (bottomSupport r).primeFactors
  obtain ⟨d, -, hd, -, hsep⟩ := exists_separating_extension_prime S
    (fun _ => Nat.prime_of_mem_primeFactors) (bottomSupport r)
  obtain ⟨F, _, _, _, hk, z, hz, hg⟩ := exists_imaginary_step H hd.pos
  let k := algebraMap H F
  have hi' : k i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have hw' : k w ^ 2 = -7 := by rw [← map_pow, hw, map_neg, map_ofNat]
  let R := algebraMap (𝓞 H) (𝓞 F) r
  refine ⟨F, inferInstance, inferInstance,
    bottom_modulus _ (hk.comp hj) _ hi' R ?_ ?_ ?_ ?_⟩
  · apply RingOfIntegers.ext
    change star (k (r : H)) = -k (r : H)
    rw [← map_star_CM, ← coe_star_ringOfIntegers, hr]
    exact map_neg k (r : H)
  · intro v
    obtain ⟨u, hu⟩ := hk v
    change 0 < (((Φ v).comp (algebraMap H F)) (r : H)).im
    rw [hu]
    exact hpos u
  · simpa [R, map_ofNat] using map_dvd (algebraMap (𝓞 H) (𝓞 F)) hodd
  · intro p hp h
    apply hsep F _ _ _ hi' hw' hz p
    rw [Finset.mem_insert]
    exact (bottom_support_step hd z hz hg r hp h).imp_right fun hp' =>
      Nat.mem_primeFactors.mpr ⟨hp, hp', (bottomSupport_pos hr0).ne'⟩

end Colmez
