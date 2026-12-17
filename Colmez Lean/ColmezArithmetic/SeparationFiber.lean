import ColmezArithmetic.SeparationTower

/-!
# The cyclotomic fibre of a marked embedding

Suppose n = m t, m captures the abelian conductor of F, and every
prime of n divides m. Above a fixed embedding of F and a compatible
m-th root coordinate, the q-th root coordinates are exactly the powers
1 + m k with 0 ≤ k < t. We work with the actual complex embeddings of E.
-/

noncomputable section
open NumberField New IsCyclotomicExtension IntermediateField
open scoped Classical IntermediateField
namespace Colmez

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n m t : ℕ} [NeZero n] [NeZero m]

/-- The fibre of the two restrictions at a compatible reference
embedding. The element z is the smaller cyclotomic coordinate. -/
def MarkFiber (F : Type) [Field F] [Algebra F E] (τ : E →+* ℂ) (z : E) :=
  {σ : E →+* ℂ // σ.comp (algebraMap F E) = τ.comp (algebraMap F E) ∧ σ z = τ z}

omit [NeZero n] [NeZero m] in
private theorem exponent_coprime (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (k : ℕ) :
    Nat.Coprime (1 + m * k) n := by
  apply Nat.coprime_of_dvd
  intro p hp ha hn
  exact hp.not_dvd_one ((Nat.dvd_add_left ((hs p hp hn).mul_right k)).mp ha)

private theorem lift_coordinate (τ : E →+* ℂ) {ζ : E} (hz : IsPrimitiveRoot ζ n)
    (he : n = t * m) (hab : abelianConductor F ∣ m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (k : ℕ) :
    ∃ σ : MarkFiber F τ (ζ ^ t), σ.val ζ = τ ζ ^ (1 + m * k) := by
  let ι := Ω.fieldEmb E
  let : Algebra E Ω := ι.toAlgebra
  let L := F⟮ζ ^ t⟯
  let j := ι.comp L.val.toRingHom
  let : EmbeddedNumberField L := { toAlgebra := j.toAlgebra }
  let y : L := AdjoinSimple.gen F (ζ ^ t)
  have hy : IsPrimitiveRoot y m := IsPrimitiveRoot.coe_submonoidClass_iff.mp
    (hz.pow (NeZero.pos n) he)
  have hg : Algebra.adjoin F {y} = ⊤ :=
    (IntermediateField.adjoin.powerBasis
      (Algebra.IsIntegral.isIntegral (R := F) (ζ ^ t))).adjoin_gen_eq_top
  have hd : m ∣ n := he ▸ dvd_mul_left _ _
  let a := 1 + m * k
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a (exponent_coprime hs k)
  have hu : ZMod.unitsMap hd u = 1 := by
    ext
    change ZMod.castHom hd (ZMod m) u.val = 1
    rw [show u.val = (a : ZMod n) from ZMod.coe_unitOfCoprime _ _, map_natCast]
    simp [a, ZMod.natCast_self]
  obtain ⟨g, hg'⟩ := exists_gal_cyclotomicCharMod_eq_of_abelianConductor_dvd hab hy hg hd u hu
  have hfix (x : L) : g (ι (x : E)) = ι (x : E) := g.commutes x
  let ψ := ComplexEmbedding.lift Ω τ
  have hψ (x : E) : ψ (ι x) = τ x := ComplexEmbedding.lift_algebraMap_apply Ω τ x
  let σ := ψ.comp (g.toRingHom.comp ι)
  have heq (x : L) : σ (x : E) = τ (x : E) := by
    change ψ (g (ι (x : E))) = _
    rw [hfix, hψ]
  refine ⟨⟨σ, RingHom.ext fun x => heq (algebraMap F L x), heq y⟩, ?_⟩
  have hchar : (cyclotomicCharMod Ω n g).val = (a : ZMod n) := by
    rw [hg']
    exact ZMod.coe_unitOfCoprime _ _
  have hpow : g (ι ζ) = ι ζ ^ a :=
    cyclotomicCharMod_eq_iff.mp hchar _ (by rw [← map_pow, hz.pow_eq_one, map_one])
  change ψ (g (ι ζ)) = _
  rw [hpow, map_pow, hψ]

omit [NumberField F] in
private theorem generator_ext {ζ : E} (hg : Algebra.adjoin F {ζ} = ⊤)
    {σ τ : E →+* ℂ} (hf : σ.comp (algebraMap F E) = τ.comp (algebraMap F E))
    (hζ : σ ζ = τ ζ) : σ = τ := by
  ext x
  have hx : x ∈ Algebra.adjoin F {ζ} := hg.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact (show x = ζ from hx).symm ▸ hζ
  | algebraMap a => exact RingHom.congr_fun hf a
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, map_add]
  | mul _ _ _ _ ha hb => rw [map_mul, ha, hb, map_mul]

/-- The exact cardinality of the mark fibre as a set of embeddings. -/
theorem markFiber_card (τ : E →+* ℂ) {ζ : E} (hz : IsPrimitiveRoot ζ n)
    (hg : Algebra.adjoin F {ζ} = ⊤) (he : n = t * m) (hab : abelianConductor F ∣ m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) :
    Nat.card (MarkFiber F τ (ζ ^ t)) = t := by
  have ht : NeZero t := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne n)⟩
  have hτ := hz.map_of_injective τ.injective
  have hp : IsPrimitiveRoot (τ ζ ^ m) t := hτ.pow (NeZero.pos n) (he.trans (mul_comm _ _))
  choose f hf using fun k : Fin t => lift_coordinate τ hz he hab hs k.val
  have hpow (k : Fin t) : (f k).val ζ = τ ζ * (τ ζ ^ m) ^ k.val := by
    rw [hf, pow_add, pow_one, pow_mul]
  have hinj : Function.Injective f := by
    intro i j heq
    have h := congrArg (fun σ : MarkFiber F τ (ζ ^ t) => σ.val ζ) heq
    change (f i).val ζ = (f j).val ζ at h
    rw [hpow, hpow] at h
    exact Fin.ext (hp.pow_inj i.isLt j.isLt (mul_left_cancel₀ (hτ.ne_zero (NeZero.ne _)) h))
  have hsurj : Function.Surjective f := by
    intro σ
    have hsame : σ.val ζ ^ t = τ ζ ^ t := by rw [← map_pow, ← map_pow, σ.property.2]
    have hu : (σ.val ζ / τ ζ) ^ t = 1 := by
      rw [div_pow, hsame, div_self (pow_ne_zero _ (hτ.ne_zero (NeZero.ne _)))]
    obtain ⟨k, hk, heq⟩ := hp.eq_pow_of_pow_eq_one hu
    refine ⟨⟨k, hk⟩, Subtype.ext (generator_ext hg ((f _).property.1.trans σ.property.1.symm) ?_)⟩
    rw [hpow]
    change τ ζ * (τ ζ ^ m) ^ k = _
    rw [heq, mul_div_cancel₀ _ (hτ.ne_zero (NeZero.ne _))]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_fin]

end Colmez
