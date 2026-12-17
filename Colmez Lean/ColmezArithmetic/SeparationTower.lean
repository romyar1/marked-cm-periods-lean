import ColmezArithmetic.SeparationBottom
import ColmezArithmetic.SeparationSelection

/-!
# The fixed split prime and the cyclotomic tower

The congruence fixing the split prime gives separation through i.
At each stage all primes dividing the stage modulus are therefore
separated. We choose the induced CM type on the actual cyclotomic
field and carry along the individual marked embedding.
-/

noncomputable section
open NumberField New Filter Real IsCyclotomicExtension
open scoped Classical
namespace Colmez

open Scales
variable {K F E : Type} [Field K] [CMType K] [Field F] [CMType F]

/-- An extension of the fixed bottom data by the prime ℓ and its
splitting and congruence certificates. -/
structure RefinedBottom (d : BottomData K F) where
  ℓ : ℕ
  prime : ℓ.Prime
  fresh : d.Q₀ < ℓ
  congruent : ℓ ≡ 1 [MOD d.Q₀]
  split : SplitsCompletely (galoisClosureC F) ℓ

theorem BottomData.refine_of_window (d : BottomData K F)
    (hw : SplitWindow (galoisClosureC F)) : Nonempty (RefinedBottom d) := by
  obtain ⟨c, hc, hsplit⟩ := hw
  have hwidth := level_width d.modulus_pos 1 hc one_pos
  obtain ⟨x, h, hx, hL, hh⟩ := (hwidth.and ((eventually_ge_atTop 1).and
    ((five_L_le_x d.modulus_pos).and
      ((tendsto_L d.modulus_pos).eventually (eventually_gt_atTop (log d.Q₀)))))).exists
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hu : NeZero (levelModulus 1 d.Q₀ x) :=
    ⟨(levelModulus_pos one_pos d.modulus_pos x).ne'⟩
  have hL' : L d.Q₀ x ≤ (x : ℝ) ^ 3 :=
    (show L d.Q₀ x ≤ x by linarith).trans (le_self_pow₀ hx' (by decide))
  obtain ⟨h₁, h₂, h₃⟩ := h _ ⟨le_rfl, hL'⟩
  obtain ⟨p, hp, he, hs, hlog⟩ := hsplit h₁ h₂ h₃
  have hq : d.Q₀ ∣ levelModulus 1 d.Q₀ x := by
    rw [levelModulus, one_mul]
    exact dvd_pow_self _ (by positivity)
  have hlt : d.Q₀ < p := Nat.cast_lt.mp
    ((log_lt_log_iff (Nat.cast_pos.mpr d.modulus_pos) (Nat.cast_pos.mpr hp.pos)).mp
      (hh.trans_le hlog.1))
  exact ⟨⟨p, hp, hlt, he.of_dvd hq, hs⟩⟩

/-- A cyclotomic extension of a CM field is CM. -/
theorem cm_of_cyclotomic (F : Type) [Field F] [CMType F] [Field E] [NumberField E]
    [Algebra F E] {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} F E] : IsCMField E := by
  have hz := zeta_spec n F E
  have hg := adjoin_primitive_root_eq_top (A := F) hz
  apply isCMField_of_forall_exists_conj F
  intro x
  have hx : x ∈ Algebra.adjoin F {zeta n F E} := hg.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = zeta n F E := hx
    refine ⟨(zeta n F E)⁻¹, fun φ => ?_⟩
    exact (map_inv₀ φ _).trans (Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one (hz.map_of_injective φ.injective).pow_eq_one (NeZero.ne n)))
  | algebraMap a =>
    exact ⟨algebraMap F E (star a), fun φ => map_star_complex (φ.comp (algebraMap F E)) a⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a + b, fun φ => by rw [map_add, ha, hb, map_add, star_add]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a * b, fun φ => by rw [map_mul, ha, hb, map_mul, star_mul, mul_comm]⟩

namespace RefinedBottom
variable {d : BottomData K F} (b : RefinedBottom d)

/-- The fixed modulus Q = ℓ Q₀. -/
def Q := b.ℓ * d.Q₀

theorem Q_pos : 0 < b.Q := Nat.mul_pos b.prime.pos d.modulus_pos
theorem base_dvd : d.Q₀ ∣ b.Q := dvd_mul_left _ _
theorem four_dvd : 4 ∣ b.Q := ((by decide : 4 ∣ 5040).trans d.factorial).trans b.base_dvd
theorem two_dvd : 2 ∣ b.Q := (by decide : 2 ∣ 4).trans b.four_dvd
theorem three_dvd : 3 ∣ b.Q := ((by decide : 3 ∣ 5040).trans d.factorial).trans b.base_dvd

theorem separated {p : ℕ} (hp : p.Prime) (h : p ∣ b.Q) : Separated F p := by
  rcases hp.dvd_mul.mp h with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp b.prime).mp h
    have he := b.congruent.of_dvd ((by decide : 4 ∣ 5040).trans d.factorial)
    obtain ⟨a, ha, hna⟩ := separating_prime_gaussian b.prime he
    exact separated_of_sqrt (by decide : 0 < 1) (z := d.i) (by simpa using d.gaussian) ha hna
  · exact d.separated p hp h

theorem stage_support {p x : ℕ} (hp : p.Prime) : p ∣ q b.Q x ↔ p ∣ b.Q := by
  refine ⟨fun h => ?_, fun h => h.trans (dvd_mul_right _ _)⟩
  rcases hp.dvd_mul.mp h with h | h
  · exact h
  rcases hp.dvd_mul.mp h with h | h
  · exact (hp.dvd_of_dvd_pow h).trans b.two_dvd
  · exact (hp.dvd_of_dvd_pow h).trans b.three_dvd

theorem stage_separated [Field E] [CMType E] [Algebra F E] {p x : ℕ} (hp : p.Prime)
    (h : p ∣ q b.Q x) : Separated E p :=
  (b.separated hp ((b.stage_support hp).mp h)).overfield

theorem stage_different [Field E] [NumberField E] [Algebra F E] (x : ℕ)
    [IsCyclotomicExtension {q b.Q x} F E] :
    Ideal.span {algebraMap (𝓞 F) (𝓞 E) d.r} ∣ differentIdeal ℤ (𝓞 E) := by
  have : NeZero (q b.Q x) := ⟨(q_pos b.Q_pos x).ne'⟩
  exact d.different E (q b.Q x) (b.base_dvd.trans (dvd_mul_right _ _))

theorem stages_of_window (hw : SplitWindow (galoisClosureC F)) (v : InfinitePlace F) :
    ∀ᶠ x : ℕ in atTop, ∃ (E : Type) (_ : Field E) (_ : CMType E) (_ : Algebra F E)
      (_ : IsCyclotomicExtension {q b.Q x} F E), TypeExtends (algebraMap F E) ∧
      (∃ w : InfinitePlace E, (Φ w).comp (algebraMap F E) = Φ v) ∧
      Nonempty (SplitLevels F E (discr F).natAbs b.Q x) := by
  have hC := Int.natAbs_pos.mpr (discr_ne_zero F)
  filter_upwards [levels_of_splitWindow hw hC b.Q_pos b.two_dvd b.three_dvd] with x h
  let E := CyclotomicField (q b.Q x) F
  have : NeZero (q b.Q x) := ⟨(q_pos b.Q_pos x).ne'⟩
  have hcm : IsCMField E := cm_of_cyclotomic F (n := q b.Q x)
  obtain ⟨t, ht⟩ := exists_induced_type F E (algebraMap F E)
  exact ⟨E, inferInstance, t, inferInstance, inferInstance, ht, ht.lift_mark v, h E⟩

end RefinedBottom
end Colmez
