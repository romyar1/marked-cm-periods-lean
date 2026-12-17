import ColmezArithmetic.GoodProjection
import ColmezArithmetic.GoodReverse
import ColmezArithmetic.GoodFrame

/-!
# Orientation of all nonintegral bivariate factors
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

open Local.Fixed Local.Good MvPowerSeries

variable {I : Type} (e : I ≃ InfinitePlace s.L) (i k : I)

/-- An ordered pair of formal directions, allowing repeated marks. -/
def pairAt {σ : Type} (Z : I → MvPowerSeries σ ℂ_[p.val]) : Bool → MvPowerSeries σ ℂ_[p.val] :=
  fun b => if b then Z k else Z i

namespace Bivariate

variable {s M B p ι e i k} {F : MvPowerSeries Bool ℂ_[p.val]} (h : s.Bivariate M B p ι e i k F)

include h in
omit [IsGalois ℚ K] in
theorem adjoint_reverse (z : 𝓞 s.L) :
    Equivalent (rescale (pair (s.dualValueAt M B p ι (e i) z) 1) F)
      (rescale (pair 1 (s.valueAt M B p ι (e k) z)) F) := by
  have hc (v : InfinitePlace s.L) (w : 𝓞 s.L) :
      s.dualValueAt M B p ι v w = s.valueAt M B p ι v ((conjugation s.L).val • w) := rfl
  have ht := h.adjoint ((conjugation s.L).val • z)
  rwa [hc,← mul_smul,(conjugation s.L).sq, one_smul,← hc] at ht

/-- Reverse orientation uses adjunction with the conjugate integer. -/
def reversed {r d : ℕ} (hr : 0 < r) (hd : r ≤ d) (hc : Nat.Coprime r d)
    (hm : d ≤ Scales.boxes a.Q s.f x)
    (hn : ∃ n, PowerSeries.coeff n (project r d F) ∉ valRingCp p.val) : s.Ray M B p ι e where
  source := k
  other := i
  r := d
  d := r
  positive := hr
  ordered := hd
  primitive := hc.symm
  degree := hm
  F := project r d F
  origin := (project_origin _ _ _).trans h.origin
  nonintegral := hn
  left := (project_additive hr hc h.origin h.cube).2
  right := (project_additive hr hc h.origin h.cube).1
  adjunction z := project_transpose hr hc h.origin _ _ (h.adjoint_reverse z)

local notation "H₀" => Scales.boxes a.Q s.f x

include h in
omit [IsGalois ℚ K] in
theorem orient (d : ↥(active F H₀)) :
    ∃ R : s.Ray M B p ι e, ∀ {σ : Type} [Finite σ] (Z : I → MvPowerSeries σ ℂ_[p.val]),
      specialized F H₀ (pairAt p i k Z) d = R.value H₀ (Z R.source) (Z R.other) := by
  obtain ⟨hd,hn⟩ := mem_filter.mp d.property
  obtain ⟨h₁,h₂,hc,hm₁,hm₂⟩ := interior_mem hd
  rcases le_total d.val.2 d.val.1 with hle | hle
  · exact ⟨h.ray h₂ hle hc hm₁ hn,fun _ => rfl⟩
  · refine ⟨h.reversed h₁ hle hc hm₂ hn,?_⟩
    intro σ _ Z
    change MatrixCongruence.evaluate H₀ _
        (MatrixCongruence.jet H₀ (Z i ^ d.val.1 * Z k ^ d.val.2)) =
      MatrixCongruence.evaluate H₀ _
        (MatrixCongruence.jet H₀ (Z k ^ d.val.2 * Z i ^ d.val.1))
    rw [mul_comm]
    rfl

end Bivariate
end Colmez.ChosenBottom.Stage
