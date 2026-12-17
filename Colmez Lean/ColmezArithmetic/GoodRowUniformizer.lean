import ColmezArithmetic.GoodLocalRows
import ColmezArithmetic.GoodUniformizer

/-!
# All Frobenius rows of one factor see the same uniformizer norm
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
open Local.Good
open New.Colmez

variable {I : Type} [Fintype I] (e : I ≃ InfinitePlace s.L) (i : I)

def localPlace : FinPlace s.L :=
  placeOfEmb ((s.restricted M B p ι).comp (s.label M (e i)).toRingHom)

omit [IsGalois ℚ K] in
theorem frobeniusRow_place {n : ℕ} {j : I} (hj : j ∈ s.frobeniusRow M B p ι e i n) :
    s.localPlace M B p ι e j = s.localPlace M B p ι e i := by
  let φ := s.restricted M B p ι
  let q := (placeOfEmb φ).asIdeal
  let ρ := s.label M (e j)
  let τ := s.label M (e i)
  have hr : ρ ∈ residueFiber τ p φ n := (mem_filter.mp hj).2
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext z
  have hh : integralLabel ρ z - integralLabel τ z ^ (p.val ^ n) ∈ q :=
    (mem_placeOfEmb φ _).mpr ((mem_filter.mp hr).2 z)
  unfold localPlace
  rw [mem_placeOfEmb,mem_placeOfEmb]
  change ‖φ (integralLabel ρ z : 𝓞 M.M)‖ < 1 ↔ ‖φ (integralLabel τ z : 𝓞 M.M)‖ < 1
  rw [← mem_placeOfEmb,← mem_placeOfEmb,← (placeOfEmb φ).isPrime.pow_mem_iff_mem
    (r := integralLabel τ z) (p.val ^ n) (pow_pos p.property.pos _)]
  exact ⟨fun h => by simpa only [sub_sub_cancel] using q.sub_mem h hh,
    fun h => by simpa only [sub_add_cancel] using q.add_mem hh h⟩

omit [IsGalois ℚ K] in
theorem row_uniformizer_norm (z : 𝓞 s.L) (hz : z ∈ (s.localPlace M B p ι e i).asIdeal)
    (hz' : z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2)
    {n : ℕ} {j : I} (hj : j ∈ s.frobeniusRow M B p ι e i n) :
    ‖s.valueAt M B p ι (e j) z‖ = (p.val : ℝ) ^ (-(1 / (s.rowRamification M B p ι e i : ℝ))) := by
  have he := s.frobeniusRow_place M B p ι e i hj
  have h₁ : z ∈ (s.localPlace M B p ι e j).asIdeal := he.symm ▸ hz
  have h₂ : z ∉ (s.localPlace M B p ι e j).asIdeal ^ 2 := he.symm ▸ hz'
  rw [valueAt,PadicComplex.norm_extends]
  refine (uniformizer_norm p ((s.restricted M B p ι).comp (s.label M (e j)).toRingHom)
    z h₁ h₂).trans ?_
  exact congrArg (fun w : FinPlace s.L =>
    (p.val : ℝ) ^ (-(1 / (w.asIdeal.ramificationIdx ℤ : ℝ)))) he
end Colmez.ChosenBottom.Stage
