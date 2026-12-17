import ColmezArithmetic.RankPointData

/-!
# The local normalizations of all graded lattices

The modulus generator and the chosen algebraic integer have the
same valuation at every place. Multiplying by the conjugate removes
the choice of half. The remaining factor of the Weil idele cancels
the defect in the generic character.
-/
noncomputable section
open New New.Seesaw NumberField SharedLean.CM Valued
open scoped Classical

namespace Colmez.RankFilling

variable {E : Type} [Field E] [CMType E]

theorem generator_norm (𝔪 : Modulus E) {u : 𝓞 E} {M : ℕ} (hM : M ≠ 0)
    (hm : 𝔪.ideal = Ideal.span {u}) (hu : u * star u = M) (w : FinPlace E) :
    v ((𝔪.generator.val * star 𝔪.generator.val) w) = w.valuation E (M : E) := by
  have h0 : u ≠ 0 := left_ne_zero_of_mul (hu.trans_ne (Nat.cast_ne_zero.mpr hM))
  have hv (p : FinPlace E) :
      v (𝔪.generator.val p) = v (algebraMap E (𝔸f E) (u : E) p) := by
    rw [Modulus.valued_generator, hm]
    exact (p.intValuation_eq_exp_neg_multiplicity h0).symm.trans
      (v_algebraMap_eq_intValuation _).symm
  have he : (u : E) * star (u : E) = M := by
    rw [← coe_star_ringOfIntegers]
    change ((u * star u : 𝓞 E) : E) = _
    simp [hu]
  rw [finAdele_mul_apply, map_mul, v_star_apply, hv, hv, ← v_star_apply, ← map_mul,
    ← finAdele_mul_apply, star_algebraMap_finAdele, ← map_mul, he]
  exact v_algebraMap_eq_valuation _

theorem defect_generator [WeilData E] (g : (𝔸f E)ˣ) :
    (skew E).defectIdele⁻¹ * ((WeilData.α / star g) * star (WeilData.α / star g)) =
      (g * star g)⁻¹ := by
  rw [defect, alphaNorm, div_eq_mul_inv, star_mul, star_inv, star_star]
  simp only [mul_inv_rev]
  simp [mul_assoc, mul_left_comm, mul_comm]

end Colmez.RankFilling

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

abbrev rowPlaces := RankScalar.places l.N (s.branch hx l hc).z
abbrev rowPi := terminalIdele l.terminal.prime (s.branch hx l hc).norm

theorem row_split : IsSplitSquarefree (s.rowPlaces hx l hc) (l.N : s.L) (s.rowPi hx l hc) := by
  refine ⟨?_, fun w ↦ ?_, fun w hw h ↦ ?_⟩
  · rw [map_natCast, terminal_norm]
  · rw [terminal_valuation _ l.terminal.stageSplit]
    simp only [rowPlaces, RankScalar.places_iff l.terminal.prime (s.branch hx l hc).norm]
  · exact RankScalar.star_away l.terminal.prime l.terminal.stageSplit (s.branch hx l hc).norm hw
      ((RankScalar.places_iff l.terminal.prime (s.branch hx l hc).norm).mp h)

variable [WeilData s.L]
def rowIdele : (𝔸f s.L)ˣ := WeilData.α / star (s.characters hx l hc).𝔪.generator

def latticeScale (r : ℕ) : unitary (𝔸f s.L) :=
  divStar (s.rowIdele hx l hc) ^ ((m x - 1 - r + 2) / 2)

theorem row_twist : star (1 : (𝔸f s.L)ˣ) / s.rowIdele hx l hc =
    star (s.characters hx l hc).𝔪.generator / WeilData.α := by simp [rowIdele]

theorem row_valuation (w : FinPlace s.L) :
    Valued.v (algebraMap s.L (𝔸f s.L) (s.initialConstant l).val w) =
      Valued.v (((skew s.L).defectIdele⁻¹.val *
        ((s.rowIdele hx l hc).val * star (s.rowIdele hx l hc).val)) w) := by
  let g := (s.characters hx l hc).𝔪.generator
  have hi (d : (𝔸f s.L)ˣ) : d⁻¹.val w = (d.val w)⁻¹ :=
    eq_inv_of_mul_eq_one_left (congrArg (fun z : 𝔸f s.L ↦ z w) d.inv_mul)
  have hv := generator_norm (s.characters hx l hc).𝔪
    (Nat.mul_ne_zero l.first.prime.ne_zero l.second.prime.ne_zero)
    (s.characters hx l hc).ideal (s.branch hx l hc).aux_norm w
  change Valued.v (algebraMap s.L (𝔸f s.L) (↑(l.p₀ * l.p₁ : ℕ) : s.L)⁻¹ w) =
    Valued.v (((skew s.L).defectIdele⁻¹ * ((WeilData.α / star g) * star (WeilData.α / star g))).val w)
  rw [defect_generator, hi]
  have he (c : s.L) : Valued.v (algebraMap s.L (𝔸f s.L) c w) = w.valuation s.L c :=
    v_algebraMap_eq_valuation _
  rw [he, map_inv₀, map_inv₀]
  exact congrArg Inv.inv hv.symm

end Colmez.ChosenBottom.Stage
