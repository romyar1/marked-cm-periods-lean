import ColmezArithmetic.GoodAxis

/-!
# Integral rays do not contribute to the matrix comparison
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed MatrixCongruence Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Finite σ]
    {F : MvPowerSeries Bool ℂ_[p]} {H : ℕ}

def active (F : MvPowerSeries Bool ℂ_[p]) (H : ℕ) : Finset (ℕ × ℕ) :=
  (interior H).filter (fun d => ∃ n, PowerSeries.coeff n (project d.1 d.2 F) ∉ valRingCp p)

def specialized (F : MvPowerSeries Bool ℂ_[p]) (H : ℕ)
    (v : Bool → MvPowerSeries σ ℂ_[p]) (d : ℕ × ℕ) : Jet σ ℂ_[p] H :=
  evaluate H (fun n => jet H (C (PowerSeries.coeff n (project d.1 d.2 F))))
    (jet H (v false ^ d.1 * v true ^ d.2))

theorem inactive_integral {v : Bool → MvPowerSeries σ ℂ_[p]}
    (hi : ∀ i, IntegralThrough (valRingCp p) H (v i)) {d : ℕ × ℕ}
    (hd : d ∈ interior H) (hn : d ∉ active F H) :
    specialized F H v d ∈ integralJets σ (valRingCp p) H := by
  let S := integralJets σ (valRingCp p) H
  have hcoeff (n : ℕ) : PowerSeries.coeff n (project d.1 d.2 F) ∈ valRingCp p := by
    by_contra hh
    exact hn (mem_filter.mpr ⟨hd,n,hh⟩)
  unfold specialized evaluate
  apply S.sum_mem
  intro n _
  apply S.mul_mem (jet_C_mem (hcoeff n))
  apply S.pow_mem
  rw [map_mul,map_pow,map_pow]
  exact S.mul_mem (S.pow_mem (jet_mem_iff.mpr (hi _)) _) (S.pow_mem (jet_mem_iff.mpr (hi _)) _)

theorem jet_all_directions (hf : F.constantCoeff = 1) (ha : VanishingAxes F)
    {v : Bool → MvPowerSeries σ ℂ_[p]} (hv : ∀ i, (v i).constantCoeff = 0) (H : ℕ) :
    jet H (F.subst v) = ∏ d ∈ interior H, specialized F H v d := by
  rw [jet_subst_congr hv (jet_interior hf ha H),
    ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hv), map_prod,map_prod]
  apply prod_congr rfl
  intro d hd
  obtain ⟨hr,_,hc,_⟩ := interior_mem hd
  rw [substAlgHom_apply]
  exact jet_balanced_subst hr hc hf H hv

theorem jet_active (hf : F.constantCoeff = 1) (ha : VanishingAxes F)
    {v : Bool → MvPowerSeries σ ℂ_[p]} (hv : ∀ i, (v i).constantCoeff = 0)
    (hi : ∀ i, IntegralThrough (valRingCp p) H (v i)) :
    Compared (integralJets σ (valRingCp p) H) (jet H (F.subst v))
      (∏ d : ↥(active F H), specialized F H v d) := by
  rw [jet_all_directions hf ha hv]
  change Compared _ _ (∏ d ∈ (active F H).attach, specialized F H v d.val)
  refine ⟨∏ d ∈ interior H \ active F H, specialized F H v d,?_,?_⟩
  · exact Subring.prod_mem _ (fun d hd =>
      inactive_integral hi (mem_sdiff.mp hd).1 (mem_sdiff.mp hd).2)
  · rw [prod_attach,prod_sdiff (show active F H ⊆ interior H from filter_subset _ _)]

end Colmez.Local.Good
