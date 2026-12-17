import ColmezArithmetic.SeparationAuxModulus

/-!
# The auxiliary character of the marked tower

The rational unitary elements with integral finite part are q-th
roots of unity by Kronecker and the torsion calculation for this
cyclotomic compositum. Thus the residue prescription extends to an
automorphic character. The modulus and its character are obtained
for any Gaussian generator used by the two auxiliary levels.
-/

noncomputable section
open New NumberField MulChar Finset IsCyclotomicExtension
open scoped Classical
namespace Colmez
variable {K : Type} [Field K] [CMType K]

theorem auxiliary_of_orders (𝔪 : Modulus K) (h𝔪 : Nonempty 𝔪.places) {q u m : ℕ}
    (hq : 0 < q) (hu : 8 * m < u)
    (ht : ∀ γ : unitary K, IsIntegral ℤ (γ : K) → (γ : K) ^ q = 1)
    (hd : ∀ w ∈ 𝔪.places, q * u ∣ Nat.card (ResField w) - 1) :
    ∃ c : Auxiliary 𝔪 m, ∀ w ∈ 𝔪.places, orderOf (c.ψ w) = u := by
  have hloc (w : FinPlace K) : ∃ χ : MulChar (ResField w) ℂ,
      (w ∈ 𝔪.places → orderOf χ = u) ∧ (w ∉ 𝔪.places → χ = 1) ∧
      ∀ z : ResField w, z ^ q = 1 → χ z = 1 := by
    by_cases hw : w ∈ 𝔪.places
    · let := Fintype.ofFinite (ResField w)
      have h := hd w hw
      rw [Nat.card_eq_fintype_card] at h
      obtain ⟨χ, hχ, he⟩ := local_character (ResField w) hq (by omega) h
      exact ⟨χ, fun _ => hχ, fun hh => (hh hw).elim, he⟩
    · exact ⟨1, fun hh => (hw hh).elim, fun _ => rfl,
        fun _ hz => MulChar.one_apply (IsUnit.of_pow_eq_one hz hq.ne')⟩
  choose ψ horder hoff hkill using hloc
  have hχ : ∃ χ : AutChar K, χ.HasWeight 0 ψ := by
    refine AutChar.exists_hasWeight_of_prod_eq_one (S := (Set.toFinite 𝔪.places).toFinset)
      (fun w hw => hoff w (by simpa using hw)) fun γ hγ => ?_
    have he := ht γ (algebraMap_mem_Ô.mp hγ)
    simp only [Pi.zero_apply, zpow_zero, prod_const_one, one_mul]
    exact prod_eq_one fun w _ => hkill w _ (by simp [← map_pow, he, ← OneMemClass.one_def])
  obtain ⟨χ, he⟩ := hχ
  exact ⟨⟨χ, ψ, he, hoff, fun w hw => hu.trans_eq (horder w hw).symm, h𝔪⟩, horder⟩

namespace ChosenBottom.Stage
open Scales
variable {E : Type} [Field E] [NumberField E] {S : SharedLean.CM.EmbeddingType E}
    {η : E →ₐ[ℚ] ℂ} {a : ChosenBottom S η} {x : ℕ} (s : a.Stage x) (l : s.Levels)

theorem integral_unitary_pow (γ : unitary s.L) (hγ : IsIntegral ℤ (γ : s.L)) :
    (γ : s.L) ^ q a.Q x = 1 := by
  let := a.t
  have : NeZero (q a.Q x) := ⟨(q_pos a.Q_pos x).ne'⟩
  have h : IsOfFinOrder (γ : s.L) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, NeZero.pos _, pow_torsionOrder_eq_one γ hγ⟩
  exact torsion_pow_eq_one s.prim (adjoin_primitive_root_eq_top (A := a.F) s.prim)
    (a.data.abelian.trans (a.refined.base_dvd.trans (dvd_mul_right _ _)))
    (even_iff_two_dvd.mpr (a.refined.two_dvd.trans (dvd_mul_right _ _))) h

/-- The exact modulus, the auxiliary character and every local order.
There is no lower threshold on x once the split levels are given. -/
theorem auxiliary {z : 𝓞 s.L} (hz : z * star z = ((l.p₀ * l.p₁ : ℕ) : 𝓞 s.L)) :
    ∃ 𝔪 : Modulus s.L, 𝔪.ideal = Ideal.span {z} ∧ ∃ c : Auxiliary 𝔪 (m x),
      ∀ w ∈ 𝔪.places, orderOf (c.ψ w) = auxOrder (discr a.F).natAbs a.Q x := by
  let := a.t
  obtain ⟨𝔪, hm, hne⟩ := s.chosen_modulus l hz
  refine ⟨𝔪, hm, auxiliary_of_orders 𝔪 hne (q_pos a.Q_pos x) ?_
    s.integral_unitary_pow (s.chosen_order l hz hm)⟩
  exact auxOrder_large (Int.natAbs_pos.mpr (discr_ne_zero a.F)) a.Q_pos
    a.refined.two_dvd a.refined.three_dvd x

end ChosenBottom.Stage
end Colmez
