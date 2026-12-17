import ColmezArithmetic.SeparationDifferent

/-!
# Prime support of the maximal abelian conductor

If p is unramified in F, we can remove one factor p from any
cyclotomic modulus for its abelian subfield. Indeed an automorphism
fixing the smaller roots of unity acts trivially on the residue of
the larger cyclotomic integer ring. The discriminant then forces the
two embeddings of the abelian subfield to coincide. Minimality gives
the required support statement, with no class field theory hypothesis.
-/

noncomputable section
open NumberField New IsLocalRing IsCyclotomicExtension
open scoped Classical
namespace Colmez

private def integralAtPlace {L : Type} [Field L] [NumberField L]
    (A : ClosurePlace) (e : L →+* Ω) : 𝓞 L →+* A :=
  (e.comp (algebraMap (𝓞 L) L)).codRestrict A fun x =>
    Subring.isIntegrallyClosedIn_iff.mp inferInstance
      (show IsIntegral ℤ (e (x : L)) from x.property.map e.toIntAlgHom).tower_top

private theorem cyclotomic_residue_fixed {m p : ℕ} [NeZero m] [Fact p.Prime]
    (A : ClosurePlace) (hA : A.valuation p < 1)
    (σ : Gal(Ω/ℚ)) (hσ : σ ∈ cycloGalGroup m)
    (z : 𝓞 (cycloField (p * m))) :
    A.valuation (σ ((z : cycloField (p * m)) : Ω) - ((z : cycloField (p * m)) : Ω)) < 1 := by
  have hp : p.Prime := Fact.out
  let L := cycloField (p * m)
  let e : L →+* Ω := L.val.toRingHom
  let f := integralAtPlace A (σ.toRingHom.comp e)
  let g := integralAtPlace A e
  have hchar : CharP (ResidueField A) p := by
    rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (residue A),
      residue_eq_zero_iff, A.valuation_lt_one_iff]
    simpa using hA
  have hz := zeta_spec (p * m) ℚ L
  have he : f hz.toInteger ^ p = g hz.toInteger ^ p := by
    apply Subtype.ext
    let ζ := zeta (p * m) ℚ L
    change (σ (e ζ)) ^ p = (e ζ) ^ p
    rw [← map_pow]
    have hfix : cyclotomicCharMod Ω m σ = 1 := hσ
    have hpow : (e ζ ^ p) ^ m = 1 := by rw [← pow_mul, ← map_pow, hz.pow_eq_one, map_one]
    have hx := (cyclotomicCharMod_eq_iff (Ω := Ω) (g := σ) (N := m) (a := 1)).mp
      (by simp [hfix]) _ hpow
    rw [pow_one] at hx
    exact hx
  have heq : ((residue A).comp f).toIntAlgHom = ((residue A).comp g).toIntAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz)
    rintro _ rfl
    apply frobenius_inj (ResidueField A) p
    change (residue A (f hz.toInteger)) ^ p = (residue A (g hz.toInteger)) ^ p
    rw [← map_pow (residue A), he, map_pow (residue A)]
  have h : residue A (f z) = residue A (g z) := DFunLike.congr_fun heq z
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, A.valuation_lt_one_iff] at h
  exact h

/-- A subfield has no new ramified rational primes. -/
theorem discr_support_subfield (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    (discr K).natAbs ∣ (discr L).natAbs := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (Module.finrank_pos (R := K) (M := L)).ne') _

private theorem remove_unramified_factor (F : Type) [Field F] [NumberField F]
    {p m : ℕ} [hp : Fact p.Prime] [NeZero m] (hd : ¬ p ∣ (discr F).natAbs)
    (h : abelianConductor F = p * m) (x : abelianSubfield F) :
    Ω.fieldEmb F x.val ∈ cycloField m := by
  let B := abelianSubfield F
  let φ : B →+* Ω := (Ω.fieldEmb F).comp B.val.toRingHom
  let L := cycloField (p * m)
  have hφ (y : B) : φ y ∈ L := by
    exact map_mem_cycloField_of_abelianConductor_dvd (show abelianConductor F ∣ p * m by rw [h])
      (Ω.fieldEmb F) y.property
  let j : B →+* L := φ.codRestrict L hφ
  have hb : ¬ (p : ℤ) ∣ discr B :=
    fun h' => hd ((Int.natCast_dvd.mp h').trans (discr_support_subfield B F))
  let A := placeOver (ratPlace hp.out)
  have hA : A.valuation p < 1 :=
    (FinPlace.isPlaceOver_placeOver (ratPlace hp.out)).valuation_natCast_lt_one_iff.mpr
      (Ideal.mem_span_singleton_self _)
  intro σ
  have he : σ.val.toRingHom.comp φ = φ := by
    apply ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr hA hb
    intro y
    exact cyclotomic_residue_fixed A hA σ.val σ.property (RingOfIntegers.mapRingHom j y)
  exact RingHom.congr_fun he x

/-- Every prime dividing the conductor of the maximal abelian subfield
already divides the absolute discriminant of F. -/
theorem abelianConductor_support (F : Type) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) (h : p ∣ abelianConductor F) : p ∣ (discr F).natAbs := by
  by_contra hd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, he⟩ := h
  have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul (he ▸ (abelianConductor_pos F).ne'))
  have hle : abelianConductor F ≤ m :=
    Nat.find_min' (exists_pos_forall_mem_cycloField F)
      ⟨hm, fun _ x => remove_unramified_factor F hd he x⟩
  rw [he] at hle
  exact (lt_mul_of_one_lt_left hm hp.one_lt).not_ge hle

end Colmez
