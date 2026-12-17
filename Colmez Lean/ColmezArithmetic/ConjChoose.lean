/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePeriodIdeal.lean, lines 145–153,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjIdeals
import ColmezArithmetic.ConjLabels

/-!
# Existence of a period ideal from the diagonal CM action
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}

set_option maxHeartbeats 950000 in
theorem exists_presentation
    (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) (InfinitePlace E → ℂ))
    (cm : ∀ (a : 𝓞 E) x, markedExpMap (M := M) u
      (fun i ↦ ρ (Φ i (a : E)) * x i) = a • markedExpMap u x) :
    ∃ T : IdealPeriods M E η ρ, T.uniformisation = u := by
  have ker := (marked_spec (M := M) u).1
  let χ (i : InfinitePlace E) : E →+* ℂ := ρ.toRingHom.comp (Φ i)
  have dim : Module.finrank ℚ E = Module.finrank ℝ (InfinitePlace E → ℂ) := by
    rw [finrank_real_of_complex, Module.finrank_fintype_fun_eq_card, finrank_eq_two_mul_card_infinitePlace]
  have stable (a : 𝓞 E) (v : InfinitePlace E → ℂ) (hv : v ∈ u.lattice) :
      (fun j ↦ χ j a * v j) ∈ u.lattice :=
    (ker _).mp ((cm a v).trans (by rw [(ker v).mpr hv, smul_zero]))
  obtain ⟨b,J,ne,one,lat⟩ := exists_fractionalIdeal_of_stable_periods χ u.lattice dim stable
  have nJ : J ≠ 0 := fun h ↦ one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp (h ▸ one))
  obtain ⟨α,hα⟩ := exists_finiteGenerator_of_fractionalIdeal J nJ
  exact ⟨⟨u,b,α,ne,cm,by simpa only [← hα] using! lat⟩,rfl⟩

end Colmez.Vacuum.IdealPeriods
