import ColmezArithmetic.GoodWildPresent
import ColmezArithmetic.GoodWildChart

/-!
# The unscaled local input from smooth row charts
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
open Local.Good Local.Ordinary Local.Fixed MvPowerSeries
open Tate.LeadingCoefficient

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val) (U : MvPowerSeries I ℂ_[p.val])

/-- Smooth local factors with rows indexed by the actual residue
embeddings. There are no p-adic coefficient estimates on the
exponential or the two multiplication series in this input. -/
def RowParameters : Prop :=
  ∀ i, ∃ (h ram : ℕ) (d : ℕ → ℕ) (k : Fin h)
      (D : Coord h d → MvPowerSeries I ℂ_[p.val]) (v u : I → ℂ_[p.val]) (ζ : ℂ_[p.val]),
    (placeOfEmb ((s.restricted M B p ι).comp (s.label M (e i)).toRingHom)).asIdeal.ramificationIdx ℤ = ram ∧
    (∀ n : ℕ, residueMarked (s.localType M) (s.label M (e i)) p (s.restricted M B p ι)
      (n+1) = d ((k.val+n+1) % h)) ∧ RowChart P i ram d k D v u ζ

omit [IsGalois ℚ K] in
theorem wildParameters_of_rows (h : s.RowParameters M B p ι e P) :
    s.WildParameters M B p ι e P := by
  intro i
  obtain ⟨l,r,d,k,D,v,u,ζ,hr,hd,H⟩ := h i
  exact ⟨l,r,d,k,hr,hd,H.axis⟩

omit [IsGalois ℚ K] in
theorem unscaledData_of_rows {L : Local.Family I p.val}
    (hU : s.SmoothFrame M B p ι e P U) (hF : ∀ j, SmoothMatrix P U (L.F j))
    (hf : p.val ∣ a.Q → s.SmoothSimilitudes M B p ι e P U ∧
      SmoothAddition P ∧ s.RowParameters M B p ι e P)
    (hg : ¬p.val ∣ a.Q → p.val ≤ Y x → s.MarkedParameters M B p ι e P) :
    s.UnscaledData M B p ι e L := by
  refine s.unscaledData_of_charts M B p ι e P U hU hF ?_ hg
  intro hp
  obtain ⟨hv,ha,hw⟩ := hf hp
  exact ⟨hv,ha,s.wildParameters_of_rows M B p ι e P hw⟩
end Colmez.ChosenBottom.Stage
