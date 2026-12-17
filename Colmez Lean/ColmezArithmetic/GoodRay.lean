import ColmezArithmetic.GoodClassify
import ColmezArithmetic.GoodExit

/-!
# From a primitive factor to a visible Frobenius exit
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance rayPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open PowerSeries MatrixCongruence MatrixFactors

variable {I : Type} (e : I ≃ InfinitePlace s.L)

/-- A primitive nonintegral factor retained in the jet calculation.
The sides have been ordered by their degrees; its direction, exponent
and target are not assumed to be those of a Frobenius exit. -/
structure Ray where
  source : I
  other : I
  r : ℕ
  d : ℕ
  positive : 0 < d
  ordered : d ≤ r
  primitive : Nat.Coprime r d
  degree : r ≤ Scales.boxes a.Q s.f x
  F : PowerSeries ℂ_[p.val]
  origin : coeff 0 F = 1
  nonintegral : ∃ n, coeff n F ∉ valRingCp p.val
  left : PowerAdditive (valRingCp p.val) F r
  right : PowerAdditive (valRingCp p.val) F d
  adjunction : ∀ z : 𝓞 s.L, Compared (integralSeries (valRingCp p.val))
    (rescale (s.valueAt M B p ι (e source) z ^ r) F)
    (rescale (s.dualValueAt M B p ι (e other) z ^ d) F)

namespace Ray

variable {s M B p ι e} (R : s.Ray M B p ι e)

def height := Nat.log p.val R.r

omit [IsGalois ℚ K] in
theorem shape : R.r = p.val ^ R.height ∧ R.d = 1 := by
  obtain ⟨h,hr,hd⟩ := Local.Good.oriented_direction R.positive R.ordered R.primitive
    R.origin R.nonintegral R.left R.right
  exact ⟨by rw [height,hr,Nat.log_pow p.property.one_lt],hd⟩

omit [IsGalois ℚ K] in
theorem additive : MatrixFactors.Additive (valRingCp p.val) R.F := by
  apply Local.Good.additive_of_degree_one R.origin
  rw [← R.shape.2]
  exact R.right

omit [IsGalois ℚ K] in
theorem exit (hp : ¬p.val ∣ a.Q) :
    0 < R.height ∧ s.exitsAt M B p ι (e R.source) R.height ∧
      s.destination M B p ι e R.source R.height = R.other := by
  have hadj := R.adjunction
  simp only [R.shape.1,R.shape.2,pow_one] at hadj
  have h := s.frobenius_of_factor M B p ι hp R.origin R.additive R.nonintegral hadj
  obtain ⟨hpos,he,ht⟩ := s.target_of_frobenius M B p ι h
  exact ⟨hpos,he,by rw [destination,ht,e.symm_apply_apply]⟩

omit [IsGalois ℚ K] in
theorem visible (hp : ¬p.val ∣ a.Q) :
    R.height ∈ s.visible M B p ι e R.source := by
  have h := R.exit hp
  have he : p.val ^ R.height ≤ Scales.boxes a.Q s.f x := R.shape.1 ▸ R.degree
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.1,Nat.le_log_of_pow_le p.property.one_lt
    (he.trans (le_max_right _ _))⟩,h.2.1⟩

end Ray

end Colmez.ChosenBottom.Stage
