import ColmezArithmetic.ArchJet

/-! # The logarithm of the Gaussian-weighted supremum of a moved section -/

noncomputable section
open New New.Space New.stdLattice NumberField Real Matrix
open scoped Classical Matrix
namespace Colmez.Arch
variable {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    {n : Type} [Fintype n] [DecidableEq n] {V : Space E n 1} {V' : Space E' n 1}

/-- The Gaussian is `Fock.realVac z = exp (−‖z‖²/2)`. Both boundedness
and strict positivity are supplied, so the real supremum and logarithm
are taken in their ordinary domains. -/
def SectionBound (f : 𝒮 V) (H : ℝ) : Prop :=
  let w := fun z : InfinitePlace E × n → ℂ => ‖entireTheta f z * Fock.realVac z‖
  (∀ z, w z ≤ exp H) ∧ 0 < ⨆ z, w z ∧ log (⨆ z, w z) ≤ H

theorem section_bound {f : 𝒮 V} (hf : f ≠ 0) {H : ℝ} (h : ∀ w, ‖f w‖ ≤ exp H) :
    SectionBound f H := by
  let w := fun z : InfinitePlace E × n → ℂ => ‖entireTheta f z * Fock.realVac z‖
  have he (z) : w z = ‖f (realVec z)‖ := by
    unfold w entireTheta
    rw [div_mul_cancel₀ _ (by simp [Fock.realVac])]
  have hw : ∀ z, w z ≤ exp H := fun z => (he z).trans_le (h _)
  have hn : ∃ z, f (realVec z) ≠ 0 := by
    by_contra! h₀
    exact hf (eq_zero_of_apply_realVec_eq_zero h₀)
  obtain ⟨z,hz⟩ := hn
  have hp : 0 < ⨆ z, w z := lt_of_lt_of_le
    ((norm_pos_iff.mpr hz).trans_eq (he z).symm)
    (le_ciSup (show BddAbove (Set.range w) from ⟨exp H,by rintro _ ⟨u,rfl⟩; exact hw u⟩) z)
  exact ⟨hw,hp,(log_le_iff_le_exp hp).mpr (ciSup_le hw)⟩

theorem moved_vacuum_ne
    {σ : ℂ →+* ℂ} {β : 𝔸f E →+ 𝔸f E'} {Λ : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (hΛ : V.ScalesTranslationsTo V' σ β Λ)
    (hβ : ∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n)
    (hsurj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y)
    (hrefl : ∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E' n → x ∈ stdLattice E n)
    {g : Gf E n} {g' : Gf E' n}
    (hg : ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x))
    {c z : ℂ} (hc : Λ (c • V.vacElem) = z • V'.vacElem) (hz : z ≠ 0)
    (x : n → 𝔸f E) :
    Λ (V.ϱ (finVec x) (V.ω (1, g) (c • V.vacElem))) ≠ 0 := by
  have hr : multiplierRatioTo σ g g' ≠ 0 := norm_ne_zero_iff.mp
    ((norm_multiplierRatioTo hβ hsurj hrefl hg σ).trans_ne one_ne_zero)
  have hmem := V.finitePart.smul_mem c V.vacElem_mem_finitePart
  rw [hΛ.map_rho (omega_mem_finitePart g hmem),hΛ.map_omega hβ hsurj hrefl hg hmem,hc,
    map_smul,map_smul,map_smul]
  refine smul_ne_zero hr (smul_ne_zero hz ?_)
  intro e
  have hi := congrArg (fun f => V'.dataInner f f) e
  simp at hi

end Colmez.Arch
