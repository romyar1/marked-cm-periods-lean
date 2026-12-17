import ColmezArithmetic.GoodRay
import ColmezArithmetic.GoodSpecialize

/-!
# The good-prime matrix frame from primitive comparisons
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open MatrixCongruence

variable {I n m : Type} (e : I ≃ InfinitePlace s.L)

namespace Ray

variable {s M B p ι e} (R : s.Ray M B p ι e) {σ : Type} [Finite σ]
    {H : ℕ}

/-- A factor evaluated in its original bidegree. -/
def value (H : ℕ) (X Y : MvPowerSeries σ ℂ_[p.val]) : Jet σ ℂ_[p.val] H :=
  evaluate H (fun n => MatrixCongruence.jet H (MvPowerSeries.C (PowerSeries.coeff n R.F)))
    (MatrixCongruence.jet H (X ^ R.r * Y ^ R.d))

def factor (hp : ¬p.val ∣ a.Q) : Factor σ (valRingCp p.val) H p.val :=
  Local.Good.factor (R.exit hp).1 R.origin R.additive (by rw [← R.shape.1]; exact R.left)

omit [IsGalois ℚ K] in
theorem value_eq (hp : ¬p.val ∣ a.Q) (X : I → MvPowerSeries σ ℂ_[p.val]) :
    R.value H (X R.source) (X R.other) =
      (R.factor hp).value (MatrixCongruence.jet H
        (cellTerm p.val R.height (X R.source) (X (s.destination M B p ι e R.source R.height)))) := by
  rw [(R.exit hp).2.2, value, R.shape.1, R.shape.2, pow_one]
  rfl

end Ray

variable [Fintype I] [DecidableEq I] [Fintype n] [Fintype m] [DecidableEq m]
    (u : Local.Lists I n m (valRingCp p.val))

/-- No Frobenius exponents, target maps, scaled integrality or jet
additivity are required in the primitive factorization. -/
structure PrimitiveFrame where
  count : ℕ
  ray : Fin count → s.Ray M B p ι e
  U : m × n → MvPowerSeries (Local.Variables I m) ℂ_[p.val]
  normalized : ∀ c, MvPowerSeries.constantCoeff (U c) = 1
  diagonal : ∀ c, Compared
    (integralJets (Local.Variables I m) (valRingCp p.val) (Scales.boxes a.Q s.f x))
    (MatrixCongruence.jet (Scales.boxes a.Q s.f x) (U c) ^ 2)
    (∏ k, (ray k).value (Scales.boxes a.Q s.f x)
      (Local.coordinates u (ray k).source c) (Local.coordinates u (ray k).other c))

namespace PrimitiveFrame

variable {s M B p ι e u} (R : s.PrimitiveFrame M B p ι e u)

omit [IsGalois ℚ K] in
theorem half_unit (hp : ¬p.val ∣ a.Q) : ‖(2 : ℂ_[p.val])‖ = 1 := by
  let := a.t
  have htwo : p.val.Coprime 2 := p.property.coprime_iff_not_dvd.mpr
    (fun hd => hp (hd.trans a.refined.two_dvd))
  simpa using htwo.norm_natCast_eq_one ℂ_[p.val]

def toFrame (hp : ¬p.val ∣ a.Q) (h : s.Separated M B p ι e) :
    Local.Frame (s.plan M B p ι e hp h) (Scales.boxes a.Q s.f x) u where
  half := ⟨(2 : ℂ_[p.val])⁻¹, by rw [mem_valRingCp,norm_inv,half_unit hp,inv_one]⟩
  two_mul_half := mul_inv_cancel₀ (by norm_num)
  count := R.count
  place k := (R.ray k).source
  height k := (R.ray k).height
  exit_mem k := (R.ray k).visible hp
  factor k := (R.ray k).factor hp
  U := R.U
  normalized := R.normalized
  diagonal c := by
    have he := R.diagonal c
    refine he.trans ?_
    refine ⟨1,one_mem _,?_⟩
    rw [one_mul]
    exact Finset.prod_congr rfl fun k _ =>
      (R.ray k).value_eq hp (fun i => Local.coordinates u i c)

end PrimitiveFrame

end Colmez.ChosenBottom.Stage
