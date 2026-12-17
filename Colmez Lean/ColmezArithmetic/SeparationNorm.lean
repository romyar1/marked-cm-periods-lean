import ColmezArithmetic.SeparationTorsion
import Mathlib.FieldTheory.KummerExtension

/-!
# The auxiliary-prime norm identity

Write ζ as ξη, where η has prime order ℓ and ξ has order m coprime
to ℓ. Over F(ξ) the conjugates of η are exactly the nontrivial ℓ-th
roots. Their product formula reduces the norm of 1 + ξη to a quotient
of two norms over F. The congruence at ℓ makes these norms equal.
-/

noncomputable section
open New NumberField IsCyclotomicExtension Polynomial IntermediateField
open scoped Classical IntermediateField
namespace Colmez
variable {F L E : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Field E] [NumberField E] {n m p : ℕ} [NeZero n] [NeZero m]

/-- An exponent fixing the lower conductor gives an automorphism of
the upper cyclotomic field over F. -/
theorem cyclotomic_aut_of_congruent [Algebra F E] [Normal F E] {ζ : E}
    (hz : IsPrimitiveRoot ζ n) (hab : abelianConductor F ∣ m) (hd : m ∣ n)
    {a : ℕ} (ha : a.Coprime n) (he : a ≡ 1 [MOD m]) :
    ∃ σ : Gal(E/F), σ ζ = ζ ^ a := by
  obtain ⟨t, ht⟩ := hd
  let L := F⟮ζ ^ t⟯
  let ξ : L := AdjoinSimple.gen F (ζ ^ t)
  have hξ : IsPrimitiveRoot ξ m := IsPrimitiveRoot.coe_submonoidClass_iff.mp
    (hz.pow (NeZero.pos _) (ht.trans (mul_comm _ _)))
  have hg : Algebra.adjoin F {ξ} = ⊤ :=
    (IntermediateField.adjoin.powerBasis
      (Algebra.IsIntegral.isIntegral (R := F) (ζ ^ t))).adjoin_gen_eq_top
  obtain ⟨σ, hσ⟩ := cyclotomic_aut hξ hg hab (show m ∣ n from ⟨_, ht⟩) ha he hz.pow_eq_one
  exact ⟨σ.restrictScalars F, hσ⟩

omit [NumberField E] in
private theorem prod_one_add {η : E} (hp : p.Prime) (ho : Odd p)
    (hη : IsPrimitiveRoot η p) (ξ : E) :
    (∏ k ∈ (Finset.range p).erase 0, (1 + η ^ k * ξ)) * (1 + ξ) = 1 + ξ ^ p := by
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hη hp.pos (rfl : (-ξ) ^ p = _))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, one_pow, ho.neg_pow, mul_neg,
    sub_neg_eq_add] at h
  simpa using (Finset.prod_erase_mul (Finset.range p) (fun k => 1 + η ^ k * ξ)
    (Finset.mem_range.mpr hp.pos)).trans h.symm

omit [NumberField E] [NumberField L] in
private theorem prime_conjugate_ext [Algebra L E] {η : E} (hg : Algebra.adjoin L {η} = ⊤)
    {σ τ : Gal(E/L)} (h : σ η = τ η) : σ = τ := by
  have he : σ.toAlgHom = τ.toAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hg (by rintro _ rfl; exact h)
  ext x
  exact DFunLike.congr_fun he x

/-- The relative norm from adjoining the prime-order root. -/
theorem prime_root_norm [Algebra F L] [Algebra L E] [IsGalois L E]
    {ξ : L} (hξ : IsPrimitiveRoot ξ m) (hg : Algebra.adjoin F {ξ} = ⊤)
    (hab : abelianConductor F ∣ m) (hp : p.Prime) (ho : Odd p) (hc : p.Coprime m)
    {η : E} (hη : IsPrimitiveRoot η p) (hgη : Algebra.adjoin L {η} = ⊤) :
    Algebra.norm L (1 + η * algebraMap L E ξ) * (1 + ξ) = 1 + ξ ^ p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let S := (Finset.range p).erase 0
  have hex (k : ℕ) (hk : k ∈ S) : ∃ σ : Gal(E/L), σ η = η ^ k := by
    obtain ⟨hk0, hkp⟩ := Finset.mem_erase.mp hk
    obtain ⟨a, hap, ham⟩ := Nat.chineseRemainder hc k 1
    have hka : k.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun h => (Finset.mem_range.mp hkp).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h))).symm
    have ha : a.Coprime (p * m) := Nat.coprime_mul_iff_right.mpr
      ⟨hap.gcd_eq.trans hka, ham.gcd_eq.trans (Nat.coprime_one_left _)⟩
    have hpow : η ^ (p * m) = 1 := by rw [pow_mul, hη.pow_eq_one, one_pow]
    obtain ⟨σ, hσ⟩ := cyclotomic_aut hξ hg hab (dvd_mul_left m p) ha ham hpow
    exact ⟨σ, hσ.trans (pow_eq_pow_of_modEq hap hη.pow_eq_one)⟩
  choose σ hσ using hex
  apply (algebraMap L E).injective
  rw [map_mul, Algebra.norm_eq_prod_automorphisms, map_add, map_one, map_add, map_one, map_pow,
    ← prod_one_add hp ho hη]
  congr 1
  symm
  refine Finset.prod_bij σ (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro k hk l hl he
    apply hη.pow_inj (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
      (Finset.mem_range.mp (Finset.mem_erase.mp hl).2)
    rw [← hσ k hk, ← hσ l hl, he]
  · intro τ _
    obtain ⟨k, hk, he⟩ := hη.eq_pow_of_pow_eq_one
      (show τ η ^ p = 1 by rw [← map_pow, hη.pow_eq_one, map_one])
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact (hη.map_of_injective τ.injective).ne_one hp.one_lt (he.symm.trans (pow_zero _))
    have hm : k ∈ S := Finset.mem_erase.mpr ⟨hk0, Finset.mem_range.mpr hk⟩
    exact ⟨k, hm, prime_conjugate_ext hgη ((hσ k hm).trans he)⟩
  · intro k hk
    rw [map_add, map_one, map_mul, AlgEquiv.commutes, hσ]


/-- The two norms of the lower-order factors agree by the congruence
of the auxiliary prime modulo the fixed lower modulus. -/
theorem auxiliary_norm [Algebra F E] [IsCyclotomicExtension {p * m} F E]
    (hp : p.Prime) (ho : Odd p) (hc : p.Coprime m) (hm : 2 < m)
    (hab : abelianConductor F ∣ n) (hd : n ∣ m) (he : p ≡ 1 [MOD n])
    {ζ : E} (hz : IsPrimitiveRoot ζ (p * m)) :
    IsPrimitiveRoot (ζ ^ m * ζ ^ p) (p * m) ∧ Algebra.norm F (1 + ζ ^ m * ζ ^ p) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsGalois F E := IsCyclotomicExtension.isGalois {p * m} F E
  have hζ : IsPrimitiveRoot (ζ ^ m * ζ ^ p) (p * m) := by
    rw [← pow_add]
    apply hz.pow_of_coprime
    refine Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_add_self_left.mpr hc.symm, ?_⟩
    rw [add_comm]
    exact Nat.coprime_add_self_left.mpr hc
  refine ⟨hζ, ?_⟩
  let L := F⟮ζ ^ p⟯
  let ξ : L := AdjoinSimple.gen F (ζ ^ p)
  have hξ₀ : IsPrimitiveRoot (ζ ^ p) m := hz.pow (NeZero.pos _) rfl
  have hξ : IsPrimitiveRoot ξ m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hξ₀
  have : IsCyclotomicExtension {m} F L := hξ₀.intermediateField_adjoin_isCyclotomicExtension F
  have : IsGalois F L := IsCyclotomicExtension.isGalois {m} F L
  have hg : Algebra.adjoin F {ξ} = ⊤ :=
    (IntermediateField.adjoin.powerBasis
      (Algebra.IsIntegral.isIntegral (R := F) (ζ ^ p))).adjoin_gen_eq_top
  have hη : IsPrimitiveRoot (ζ ^ m) p := hz.pow (NeZero.pos _) (mul_comm _ _)
  have hgη : Algebra.adjoin L {ζ ^ m} = ⊤ := by
    let A := Algebra.adjoin L {ζ ^ m}
    have hle : Algebra.adjoin F {ζ ^ m * ζ ^ p} ≤ A.restrictScalars F := by
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact A.mul_mem (Algebra.subset_adjoin rfl) (A.algebraMap_mem ξ)
    rw [adjoin_primitive_root_eq_top hζ] at hle
    exact top_unique fun x _ => hle Algebra.mem_top
  have hr : Algebra.norm L (1 + ζ ^ m * ζ ^ p) * (1 + ξ) = 1 + ξ ^ p :=
    prime_root_norm hξ hg (hab.trans hd) hp ho hc hη hgη
  obtain ⟨σ, hσ⟩ := cyclotomic_aut_of_congruent hξ hab hd hc he
  have hne : 1 + ξ ≠ 0 := by
    intro hh
    have e : ξ = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm, hh])
    have h₂ : ξ ^ 2 = 1 := by rw [e]; norm_num
    exact hm.not_ge (Nat.le_of_dvd (by decide) (hξ.dvd_of_pow_eq_one 2 h₂))
  have hnorm := congrArg (Algebra.norm F) hr
  rw [map_mul, Algebra.norm_norm, ← hσ, ← map_one σ, ← map_add σ, Algebra.norm_eq_of_algEquiv, map_one σ]
    at hnorm
  exact mul_right_cancel₀ (mt Algebra.norm_eq_zero_iff.mp hne) (hnorm.trans (one_mul _).symm)


/-- The primitive root used for the splitting character can be chosen
so that the norm of 1 + ζ to F equals 1 at every single stage. -/
theorem RefinedBottom.exists_norm_one_root {K F E : Type} [Field K] [CMType K]
    [Field F] [CMType F] [Field E] [CMType E] [Algebra F E]
    {d : BottomData K F} (b : RefinedBottom d) (x : ℕ)
    [IsCyclotomicExtension {Scales.q b.Q x} F E] :
    ∃ ζ : E, IsPrimitiveRoot ζ (Scales.q b.Q x) ∧ Algebra.norm F (1 + ζ) = 1 := by
  have : NeZero d.Q₀ := ⟨d.modulus_pos.ne'⟩
  let m := d.Q₀ * Scales.T x
  have hm : 2 < m := by
    have h := Nat.le_of_dvd d.modulus_pos d.factorial
    exact (show 2 < d.Q₀ by omega).trans_le (Nat.le_mul_of_pos_right _ (Scales.T_pos x))
  have : NeZero m := ⟨by omega⟩
  have hcp : b.ℓ.Coprime d.Q₀ :=
    b.prime.coprime_iff_not_dvd.mpr (fun h => b.fresh.not_ge (Nat.le_of_dvd d.modulus_pos h))
  have h₂ : 2 ∣ d.Q₀ := (by decide : 2 ∣ 5040).trans d.factorial
  have h₃ : 3 ∣ d.Q₀ := (by decide : 3 ∣ 5040).trans d.factorial
  have hc : b.ℓ.Coprime m := hcp.mul_right
    (((hcp.of_dvd_right h₂).pow_right _).mul_right ((hcp.of_dvd_right h₃).pow_right _))
  have ho : Odd b.ℓ := b.prime.odd_of_ne_two fun he =>
    (b.prime.coprime_iff_not_dvd.mp hcp) (he.symm ▸ h₂)
  have hq : Scales.q b.Q x = b.ℓ * m := mul_assoc _ _ _
  have : NeZero b.ℓ := ⟨b.prime.ne_zero⟩
  have : IsCyclotomicExtension {b.ℓ * m} F E := hq ▸ inferInstanceAs
    (IsCyclotomicExtension {Scales.q b.Q x} F E)
  rw [hq]
  exact ⟨_, auxiliary_norm b.prime ho hc hm d.abelian (dvd_mul_right _ _) b.congruent
    (zeta_spec (b.ℓ * m) F E)⟩

end Colmez
