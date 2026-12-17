import SharedLean.CM.PeriodIdeal

/-!
# Aligning two stable period lattices

For lattices of the same CM type choose diagonal scales presenting
them as IJ and J, where I is integral and both ideals are nonzero.
No freeness of either lattice over the ring of integers is required.
-/
noncomputable section
open NumberField Module FractionalIdeal
open scoped nonZeroDivisors Classical
namespace SharedLean.CM
variable {E ι : Type*} [Field E] [NumberField E] [Fintype ι]
    {τ : ι → E →ₐ[ℚ] ℂ} {Λ Λ' : Submodule ℤ (ι → ℂ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem StablePeriods.bases (h : StablePeriods τ Λ)
    (hd : 2 * Fintype.card ι = finrank ℚ E) :
    (∃ v M, PeriodBasis τ Λ v M ∧ M ≠ 0 ∧ M ≤ 1) ∧
    (∃ v J, PeriodBasis τ Λ v J ∧ 1 ≤ J) := by
  have hpos := Module.finrank_pos (R := ℚ) (M := E)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨v,hv,hvi⟩ := period_coordinate Λ i
  have hv0 : v ≠ 0 := fun he => hvi (congrFun he i)
  have hn := h.all_nonzero hd hv hv0
  obtain ⟨N,hN,hc⟩ := h.orbit hd hv hv0
  constructor
  · let u := fun i => v i / (N : ℂ)
    have hnz := Nat.cast_ne_zero (R := ℂ) |>.mpr hN.ne'
    have hu (j) : u j ≠ 0 := div_ne_zero (hn j) hnz
    have hu0 : u ≠ 0 := fun he => hu i (congrFun he i)
    have hg (w) (hw : w ∈ Λ) : ∃ a : 𝓞 E, periodMap τ u a = (1 : ℕ) • w := by
      obtain ⟨a,ha⟩ := hc w hw
      refine ⟨a,?_⟩
      rw [one_smul]
      ext j
      have hj := congrFun ha j
      change τ j a * v j = N • w j at hj
      change τ j a * (v j / (N : ℂ)) = w j
      rw [← mul_div_assoc,hj,nsmul_eq_mul,mul_div_cancel_left₀ _ hnz]
    obtain ⟨M,hm,_,hb⟩ := h.basis_of_cover hu0 hu one_ne_zero hg
    refine ⟨u,M,hm,?_,?_⟩
    · obtain ⟨a,ha,hav⟩ := (hm.2 v).mp hv
      intro h0
      rw [h0,mem_zero_iff] at ha
      rw [ha,map_zero] at hav
      exact hv0 hav.symm
    · intro a ha
      obtain ⟨b,hb⟩ := hb a ha
      rw [Nat.cast_one,one_mul] at hb
      exact (mem_one_iff _).mpr ⟨b,hb⟩
  · obtain ⟨J,hj,hm,_⟩ := h.basis_of_cover hv0 hn hN.ne' hc
    refine ⟨v,J,hj,?_⟩
    intro a ha
    obtain ⟨b,rfl⟩ := (mem_one_iff _).mp ha
    exact (hm _).mpr (h b v hv)

variable [DiscreteTopology Λ'] [IsZLattice ℝ Λ']

theorem StablePeriods.inclusion (h : StablePeriods τ Λ) (h' : StablePeriods τ Λ')
    (hd : 2 * Fintype.card ι = finrank ℚ E) :
    ∃ (v w : ι → ℂ) (I : Ideal (𝓞 E)) (J : FractionalIdeal (𝓞 E)⁰ E),
      I ≠ ⊥ ∧ J ≠ 0 ∧ PeriodBasis τ Λ v ((I : FractionalIdeal (𝓞 E)⁰ E) * J) ∧
      PeriodBasis τ Λ' w J := by
  obtain ⟨v,M,hv,hm,hM⟩ := (h.bases hd).1
  obtain ⟨w,J,hw,hJ⟩ := (h'.bases hd).2
  have hj : J ≠ 0 := fun he => hm (bot_unique (show M ≤ ⊥ from (hM.trans hJ).trans_eq he))
  have hle : M * J⁻¹ ≤ 1 := by
    calc
      _ ≤ J * J⁻¹ := by gcongr; exact hM.trans hJ
      _ = _ := mul_inv_cancel₀ hj
  obtain ⟨I,hi⟩ := le_one_iff_exists_coeIdeal.mp hle
  have hI : I ≠ ⊥ := coeIdeal_ne_zero (K := E) |>.mp (by
    rw [hi]; exact mul_ne_zero hm (inv_ne_zero hj))
  refine ⟨v,w,I,J,hI,hj,?_,hw⟩
  rw [hi,mul_assoc,inv_mul_cancel₀ hj,mul_one]
  exact hv

end SharedLean.CM
