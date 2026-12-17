import ColmezArithmetic.SeparationSizeEdges

/-!
# A single Gaussian rate throughout the marked tower

The Weil scalar is the image of the fixed element -1/r. Restricting
any complex embedding to the bottom field therefore leaves only a
finite list of possible positive Gaussian rates, including after
conjugating the data.
-/

noncomputable section
open NumberField SharedLean.CM Finset Real Filter
open scoped Classical
namespace Colmez.ChosenBottom
variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
    {η : E →ₐ[ℚ] ℂ} (a : ChosenBottom S η)

private def rateAt (ρ : a.F →+* ℂ) : ℝ :=
  π * (ρ (-1 / (a.imaginary : a.F))).im

private theorem exists_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : a.F →+* ℂ, 0 < a.rateAt ρ → c ≤ a.rateAt ρ := by
  let b := fun ρ => if 0 < a.rateAt ρ then a.rateAt ρ else 1
  obtain ⟨ρ, _, hρ⟩ := exists_min_image univ b (univ_nonempty)
  refine ⟨b ρ, ?_, fun σ hσ => ?_⟩
  · unfold b
    split <;> first | assumption | exact zero_lt_one
  · have h := hρ σ (mem_univ _)
    simpa only [b, ite_eq_left hσ] using h

def rate : ℝ := a.exists_rate.choose

theorem rate_pos : 0 < a.rate := a.exists_rate.choose_spec.1

theorem rate_budget (D : Budget a) :
    ∀ᶠ x : ℕ in atTop, |log (1 - exp (-a.rate / 4))| ≤ (x : ℝ) ^ (D.n / 2) := by
  filter_upwards [Scales.archSize a.Q_pos, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop |log (1 - exp (-a.rate / 4))|)] with x h he
  exact he.trans (h.budget_one (by have := D.large; omega))

namespace Stage
variable {a} {x : ℕ} (s : a.Stage x)
    (W : MarkedWeil (algebraMap (𝓞 a.F) (𝓞 s.L) a.imaginary) ((discr a.F).natAbs * Scales.q a.Q x))

theorem rate_at_embedding (ρ : s.L →+* ℂ) (h : 0 < (ρ W.data.j).im) :
    a.rate ≤ π * (ρ W.data.j).im := by
  have he : π * (ρ W.data.j).im = a.rateAt (ρ.comp (algebraMap a.F s.L)) := by
    simp only [W.j_eq, rateAt, RingHom.comp_apply, map_div₀, map_neg, map_one]
    rfl
  rw [he]
  exact a.exists_rate.choose_spec.2 _ (he ▸ mul_pos pi_pos h)

theorem rate_at_place (w : InfinitePlace s.L) :
    a.rate ≤ π * (New.Φ w W.data.j).im :=
  s.rate_at_embedding W _ (@New.WeilData.im_pos s.L _ _ W.data w)

end Stage
end Colmez.ChosenBottom
