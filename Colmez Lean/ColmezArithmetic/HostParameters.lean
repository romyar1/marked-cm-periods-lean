/-
Adapted from Axiom Math, New/Reduction/SelectedCofinalPolarFamilies.lean,
lines 23–36 and 49–72, at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.HostParameterNorm
import ColmezArithmetic.HostParameterPrime

/-!
# Auxiliary CM hosts over an arbitrary totally real base

At every allowed modulus the auxiliary prime norm can be taken above
any bound. The modulus can therefore be fixed before either host is chosen.
-/

noncomputable section
namespace Colmez

open New NumberField HostParameter

variable (k : Type) [Field k] [NumberField k] [IsTotallyReal k]

theorem host_parameters_large (q₀ : ℕ) [NeZero q₀]
    (hq₀ : 18480 * discrRad k * abelianConductor k ∣ q₀) (B : ℕ) :
    ∃ P : Parameters k, P.q₀ = q₀ ∧ B < P.d := by
  have h16 : 16 ∣ q₀ :=
    ((by decide : 16 ∣ 18480).trans (dvd_mul_right _ _)).trans
      ((dvd_mul_right _ _).trans hq₀)
  let d₀ : ℕ := q₀ / 2 - 1
  have hpos := NeZero.pos q₀
  have hd₀_pos : 0 < d₀ := by
    have := Nat.le_of_dvd hpos h16
    dsimp [d₀]
    omega
  have hc : IsCoprime (d₀ : 𝓞 k) (q₀ : 𝓞 k) := by
    obtain ⟨m, hm⟩ := h16
    have hcop_nat : d₀.Coprime q₀ := by
      have h_two : d₀.Coprime 2 := (Nat.odd_iff.2 (by dsimp [d₀]; omega)).coprime_two_right
      have h_eq : q₀ = 2 * (d₀ + 1) := by dsimp [d₀]; omega
      rw [h_eq]
      exact h_two.mul_right (by simp)
    have h_ic : IsCoprime (d₀ : ℤ) (q₀ : ℤ) := by exact_mod_cast hcop_nat
    obtain ⟨a, b, hab⟩ := h_ic
    refine ⟨(a : 𝓞 k), (b : 𝓞 k), ?_⟩
    exact_mod_cast hab
  obtain ⟨δ,hδ,hp,hB,hcong⟩ := prime_generator k q₀ B
    (Nat.cast_ne_zero.mpr hd₀_pos.ne') hc
  let P : Parameters k :=
    { q₀ := q₀
      δ := δ
      dvd_q₀ := hq₀
      δ_totPos := hδ
      norm_δ_prime := hp
      q₀_dvd_and_not_dvd := q₀_dvd_and_not_dvd_of_cong hpos h16 hδ hcong }
  exact ⟨P,rfl,hB⟩

theorem host_parameters : Nonempty (New.Parameters k) := by
  obtain ⟨P,_⟩ := host_parameters_large k (18480 * discrRad k * abelianConductor k) dvd_rfl 0
  exact ⟨P⟩

end Colmez
