import ColmezArithmetic.BostDivided
import ColmezArithmetic.BostClosed

/-!
# Local primitivity of sections before principalizing the theta line
-/

noncomputable section
namespace Colmez.Vacuum

open CategoryTheory AlgebraicGeometry NumberField New
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

set_option maxHeartbeats 1100000 in
/-- A finite nonzero lattice of global sections contains a section with nonzero
reduction at each prescribed place. The section may depend on the place. -/
theorem exists_reduced_section {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [Nontrivial (M.line.H0 (𝓞 K))] [Module.Finite (𝓞 K) (M.line.H0 (𝓞 K))]
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ s : M.line.H0 (𝓞 K),
      reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) s.property.1 ≠ 0 := by
  let m := RingHom.ker (closedMap σ p)
  have hm : m ≠ ⊥ := closedMap_ker_ne_bot σ p
  have hmax : m.IsMaximal := (RingHom.ker_isPrime _).isMaximal hm
  obtain ⟨d,a,hd,hnot,hall⟩ :=
    IntegralSection.exists_coefficients_of_prime m hm hmax.ne_top
  by_contra! hv
  apply hnot
  refine SectionLine.dvd_of_preserves_sections (A := M.group) M.line σ ?_
  intro s
  refine IntegralSection.exists_divided_section (A := M.group) M.line s hd ?_
  intro i B x hx
  exact hall B _ _ (coeff_mem_of_reduced_zero σ M p s (hv s) i B x hx)

end Colmez.Vacuum
