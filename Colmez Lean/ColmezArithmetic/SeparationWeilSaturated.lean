import ColmezArithmetic.SeparationIntegralGenerator

/-!
# Saturation of the section lattice

In a torsion-free module over a number ring, an element that survives
modulo each maximal ideal generates its entire rational line. We clear
the denominators using a principal power of the offending maximal ideal.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum
variable {K : Type} [Field K] [NumberField K] {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]

private def denominators (s t : M) : Ideal (𝓞 K) where
  carrier := {d | ∃ a : 𝓞 K, d • t = a • s}
  zero_mem' := ⟨0,by rw [zero_smul,zero_smul]⟩
  add_mem' := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [add_smul,ha,hb,add_smul]⟩
  smul_mem' := by
    rintro c d ⟨a,ha⟩
    exact ⟨c*a,by rw [smul_eq_mul,mul_smul,ha,mul_smul]⟩

set_option maxHeartbeats 700000 in
theorem span_of_survives (s t : M)
    (cancel : ∀ d : 𝓞 K, d ≠ 0 → Function.Injective (fun x : M => d • x))
    (survives : ∀ (P : Ideal (𝓞 K)), P.IsMaximal → ∀ (d a : 𝓞 K),
      d • t = a • s → d ∈ P → a ∈ P)
    (rat : ∃ d a : 𝓞 K, d ≠ 0 ∧ d • t = a • s) : ∃ a : 𝓞 K, t = a • s := by
  let J := denominators (K := K) s t
  have hn : J ≠ ⊥ := by
    obtain ⟨d,a,hd,he⟩ := rat
    have h : d ∈ J := ⟨a,he⟩
    exact fun hz => hd (Ideal.mem_bot.mp (hz ▸ h))
  suffices J = ⊤ by
    obtain ⟨a,ha⟩ := show (1 : 𝓞 K) ∈ J by simp [this]
    exact ⟨a,by rwa [one_smul] at ha⟩
  by_contra hh
  obtain ⟨P,hP,hJP⟩ := Ideal.exists_le_maximal J hh
  have hnP : P ≠ ⊥ := fun h => hn (bot_unique (h ▸ hJP))
  obtain ⟨n,hn',r,hr⟩ := New.exists_ideal_pow_eq_span_singleton P
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'
  have hnr : r ≠ 0 := by
    intro h
    exact pow_ne_zero _ hnP (by simpa [h] using hr)
  have he : J * P ^ m ≤ J * P ^ (m+1) := by
    rw [hr,Ideal.mul_le]
    intro d hd x hx
    obtain ⟨a,ha⟩ := show ∃ a : 𝓞 K, d • t = a • s from hd
    have hd' := hJP hd
    have ha' := survives P hP d a ha hd'
    have dv (u : 𝓞 K) (hu : u ∈ P) : r ∣ u * x := by
      rw [← Ideal.mem_span_singleton,← hr,pow_succ']
      exact Ideal.mul_mem_mul hu hx
    obtain ⟨v,hv⟩ := dv d hd'
    obtain ⟨w,hw⟩ := dv a ha'
    have hv' : v ∈ J := by
      refine ⟨w,cancel r hnr ?_⟩
      change r • v • t = r • w • s
      rw [← mul_smul,← mul_smul,← hv,← hw,mul_comm d,mul_comm a,mul_smul,ha,mul_smul]
    rw [hv,mul_comm r v]
    exact Ideal.mul_mem_mul hv' (Ideal.subset_span rfl)
  rw [pow_succ,← mul_assoc] at he
  have h := mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero m hnP))
    (show J * P ^ m * P = J * P ^ m * 1 by
      rw [Ideal.one_eq_top,Ideal.mul_top]
      exact le_antisymm Ideal.mul_le_left he)
  exact hP.ne_top (h.trans Ideal.one_eq_top)

end Colmez.Vacuum
