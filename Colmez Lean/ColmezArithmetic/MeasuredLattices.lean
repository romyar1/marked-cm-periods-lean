import ColmezArithmetic.MeasuredDenominators
import ColmezArithmetic.MeasuredPeriod

/-!
# The geometric marked logarithm from the two integral lattice tests

At every prime, take a local cyclic generator for each of the two
actual Lie lattices. Test the first differential on the full split
order, and its opposite on the other chart by membership in that order.
The two denominator ideals determined in this way give the finite term
in the measured period. Their logarithms have the negative sign of a
denominator in the corresponding valuation.
-/

noncomputable section
open NumberField New.Colmez SharedLean.CM
open scoped Classical
namespace Colmez
open Measured
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel η S)

namespace CMModel

def transposeLabels (j : Fin A.n) := dualLabel (A.τ j)

omit [IsGalois ℚ K] in
theorem transpose_range : Set.range A.transposeLabels = (splitType η S)ᶜ := by
  ext ρ
  constructor
  · rintro ⟨j,rfl⟩
    exact (dualLabel_mem η S _).mpr (A.mark j)
  · intro h
    have hd : dualLabel ρ ∈ splitType η S :=
      (dualLabel_mem η S _).mp (by rwa [dualLabel_involution])
    rw [← A.covers] at hd
    obtain ⟨i,hi⟩ := hd
    exact ⟨i,(congrArg dualLabel hi).trans (dualLabel_involution ρ)⟩

omit [IsGalois ℚ K] in
theorem transpose_frame : CyclicFrame (fun j => A.φ.comp (A.transposeLabels j)) A.D.lattice :=
  A.frame'.dual

theorem opposite_ideal (i : Fin A.n) :
    oppositeDenom A.transposeLabels A.φ A.D.lattice i =
      (projectedIdeal (splitType η S)ᶜ (dualLabel (A.τ i))).map (integralLabel A.φ) := by
  rw [opposite_eq A.transposeLabels A.φ (dualLabel_involution.injective.comp A.distinct)
    A.transpose_frame A.D.fg, A.transpose_range]
  rfl

omit [IsGalois ℚ K] [IsCMField E] in
theorem differential_ideal (i : Fin A.n) :
    dualDenom A.τ A.φ A.C.lattice i = differentialDenom A.C.lattice i :=
  dual_eq _ _ A.frame A.C.fg i

omit [IsCMField E] in
theorem period_correction (i : Fin A.n) :
    idealLog ((projectedIdeal (splitType η S) (A.τ i)).map (integralLabel A.φ)) -
      idealLog ((fullIdeal (A.τ i)).map (integralLabel A.φ)) =
        -idealLog (dualDenom A.τ A.φ A.C.lattice i) := by
  rw [← A.covers]
  exact correction A.τ A.φ A.distinct A.frame A.C.fg i

theorem Betti.lattice_formula (b : A.Betti) (i : Fin A.n) (x y : A.Lˣ) :
    b.measured i x y =
      (b.ratio i x y - ((elementLog x - idealLog (dualDenom A.τ A.φ A.C.lattice i)) -
        (-elementLog y - idealLog (oppositeDenom A.transposeLabels A.φ A.D.lattice i)))) / 2 := by
  dsimp only [measured]
  rw [A.opposite_ideal,add_sub_assoc, A.period_correction]
  ring

end CMModel

theorem markedPeriod_eq_lattices (ha : A.Compatible) (b : A.Betti) (i : Fin A.n) (x y : A.Lˣ) :
    markedPeriod S (η.comp (A.τ i)) =
      (((b.ratio i x y - ((elementLog x - idealLog (dualDenom A.τ A.φ A.C.lattice i)) -
        (-elementLog y - idealLog (oppositeDenom A.transposeLabels A.φ A.D.lattice i)))) / 2 : ℝ) : ℂ) := by
  rw [markedPeriod_eq_measured A ha b i x y,b.lattice_formula A]

end Colmez
