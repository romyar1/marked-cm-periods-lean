import ColmezArithmetic.TerminalMonomials
import ColmezArithmetic.OrdinaryRing

/-!
# Ordinary sections and changes of tangent coordinates

The section ring controls all differential symbols at odd primes.
Multiplying each marked direction by a local unit leaves the estimate
for derivatives unchanged.
-/
noncomputable section
open New MvPowerSeries
open scoped Classical
namespace Colmez.Terminal
open Local Local.Ordinary
variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {I : Type} [Fintype I]
    {F : MvPowerSeries I ℂ}

theorem monomials_of_section (hp : ¬p ∣ 2) (h : F.map ιₚ ∈ sections I p) :
    Monomials (p := p) F := by
  obtain ⟨D,hD⟩ := sections_le I hp
  intro a
  rw [New.map_jet,MvPolynomial.map_monomial,map_one]
  simpa only [MvPolynomial.map_monomial,map_one] using
    D.jet_le (hD h) (MvPolynomial.monomial a 1)

omit [Fintype I] in
theorem monomials_of_units {u : I → ℂ} (hu : ∀ i, ‖ιₚ (u i)‖ = 1)
    (h : Monomials (p := p) (rescale u F)) : Monomials (p := p) F := by
  have hn (i : I) : u i ≠ 0 := by
    intro h0
    simpa [h0] using hu i
  have ht := h.rescale (t := fun i => (u i)⁻¹) (fun i => by simp [hu])
  rw [rescale_rescale] at ht
  have he : u * (fun i => (u i)⁻¹) = 1 := funext fun i => mul_inv_cancel₀ (hn i)
  rwa [he,rescale_one,RingHom.id_apply] at ht

end Colmez.Terminal
