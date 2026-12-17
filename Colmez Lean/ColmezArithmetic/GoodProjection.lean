import ColmezArithmetic.GoodProject
import ColmezArithmetic.GoodRay

/-!
# Primitive factor data from bivariate cube and adjunction comparisons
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

/-- A bivariate restriction of the second difference, with independent
arguments also when the two positions coincide. -/
structure Bivariate (F : MvPowerSeries Bool ℂ_[p.val]) : Prop where
  origin : F.constantCoeff = 1
  cube : AxisCube F
  adjoint : ∀ z : 𝓞 s.L,
    Equivalent (rescale (pair (s.valueAt M B p ι (e i) z) 1) F)
      (rescale (pair 1 (s.dualValueAt M B p ι (e k) z)) F)

namespace Bivariate

variable {s M B p ι e i k} {F : MvPowerSeries Bool ℂ_[p.val]} (h : s.Bivariate M B p ι e i k F)

/-- The individual scalar comparisons in a primitive direction are
consequences of the comparisons on the original two-variable series. -/
def ray {r d : ℕ} (hd : 0 < d) (hr : d ≤ r) (hc : Nat.Coprime r d)
    (hm : r ≤ Scales.boxes a.Q s.f x)
    (hn : ∃ n, PowerSeries.coeff n (project r d F) ∉ valRingCp p.val) : s.Ray M B p ι e where
  source := i
  other := k
  r := r
  d := d
  positive := hd
  ordered := hr
  primitive := hc
  degree := hm
  F := project r d F
  origin := (project_origin _ _ _).trans h.origin
  nonintegral := hn
  left := (project_additive (hd.trans_le hr) hc h.origin h.cube).1
  right := (project_additive (hd.trans_le hr) hc h.origin h.cube).2
  adjunction z := project_adjoint (hd.trans_le hr) hc h.origin _ _ (h.adjoint z)

include h in
omit [IsGalois ℚ K] in
theorem classification (hp : ¬p.val ∣ a.Q) {r d : ℕ}
    (hd : 0 < d) (hr : d ≤ r) (hc : Nat.Coprime r d)
    (hm : r ≤ Scales.boxes a.Q s.f x)
    (hn : ∃ n, PowerSeries.coeff n (project r d F) ∉ valRingCp p.val) :
    ∃ l ∈ s.visible M B p ι e i, r = p.val ^ l ∧ d = 1 ∧
      s.destination M B p ι e i l = k := by
  let R := h.ray hd hr hc hm hn
  exact ⟨R.height, R.visible hp, R.shape.1, R.shape.2, (R.exit hp).2.2⟩

end Bivariate

end Colmez.ChosenBottom.Stage
