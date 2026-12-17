import ColmezArithmetic.RayGaussian
import ColmezArithmetic.GeometricTheorem

/-!
# A single quadratic Hecke function in the averaged formula

The character comes from the quadratic extension over the maximal
real subfield. Its conductor fixes the ramified Euler factors. The
ideal-series characterization and analytic continuation remove all
dependence on how the primitive ray character was chosen.
-/
noncomputable section
open SharedLean.CM NumberField Module IntermediateField Filter
open scoped Classical Topology
namespace Colmez
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
local notation "H" => (Subgroup.zpowers (Conjugation.val (conjugation K)))

theorem quadratic_abelian : IsAbelianGalois (quadraticBase K) K := by
  rw [quadraticBase_eq]
  exact lineField_abelian _

def quadraticL : ℂ → ℂ := by
  have := quadratic_abelian K
  exact New.entireRayHeckeL (quadraticBase K) (Ray.exists_character _ (quadraticLine_odd K)).choose

theorem quadraticL_series : QuadraticSeries K (quadraticL K) := by
  have := quadratic_abelian K
  let χ := relativeLine H (signLine (conjugation K))
  let ψ := (Ray.exists_character χ (quadraticLine_odd K)).choose
  have hψ := (Ray.exists_character χ (quadraticLine_odd K)).choose_spec
  exact ⟨Ray.asIdeal ψ,hψ.2.2.1,Ray.ideal_series (abelian_hasConductor χ).1 ψ hψ.2.1⟩

theorem QuadraticSeries.unique {L L' : ℂ → ℂ}
    (h : QuadraticSeries K L) (h' : QuadraticSeries K L') : L = L' := by
  obtain ⟨ψ,hv,hL⟩ := h
  obtain ⟨ψ',hv',hL'⟩ := h'
  have ha : AnalyticOnNhd ℂ L Set.univ := fun x _ => hL.1.analyticAt x
  have ha' : AnalyticOnNhd ℂ L' Set.univ := fun x _ => hL'.1.analyticAt x
  apply ha.eq_of_eventuallyEq ha' (z₀ := (2 : ℂ))
  have ht : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [ht] with z hz
  exact (induced_product H _ hv hL z hz).trans (induced_product H _ hv' hL' z hz).symm

theorem quadraticL_ne_zero : quadraticL K 0 ≠ 0 := by
  obtain ⟨L,hL,hn⟩ := quadraticSeries_exists K (quadratic_theta (fun x => by
    have := lineField_real x
    exact abelian_theta_of_gaussian x (Ray.gaussian (lineField x))))
  rw [QuadraticSeries.unique K (quadraticL_series K) hL]
  exact hn

theorem realAverage_iff (h : EmbeddingType K → ℝ) :
    RealAverage K h ↔
      (∑ Φ, h Φ) / 2 ^ finrank ℚ (maximalRealSubfield K) =
        -(1 / 2 : ℝ) * (deriv (quadraticL K) 0 / quadraticL K 0).re -
          (1 / 4 : ℝ) * quadraticLogDiscr K := by
  refine ⟨fun ha => ha _ (quadraticL_series K),fun he L hL => ?_⟩
  rw [QuadraticSeries.unique K hL (quadraticL_series K)]
  exact he

end Colmez
