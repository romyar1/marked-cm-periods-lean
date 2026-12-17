import ColmezArithmetic.MeasuredPair

/-!
# Fractional membership on the same ambient pair

The first differential and the opposite to the second differential
are both tested in the scalar dual of the same integral order. The
second test uses the adjoint change of trivialization. It is equivalent
to testing the reciprocal vector in its original coordinates.
-/
noncomputable section
open NumberField Module New.Colmez SharedLean.CM
open scoped Classical
namespace Colmez.CMModel
open Measured

variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel η S)

namespace LocalLines
variable {A} {P : Ideal (𝓞 A.L)} (l : A.LocalLines P)

def differentialTest (i : Fin A.n) (x : A.Lˣ) (a : A.L) : Prop :=
  ∃ s : 𝓞 A.L, s ∉ P ∧ ∃ ξ : Dual (𝓞 A.L) (DeRhamFiber E (𝓞 A.L)), ∀ r,
    (ξ r : A.L) = (s : A.L) * (a * ((x : A.L) * (tensorOrbit A.τ A.φ l.ρ l.F A.frame r).val i))

def reciprocalTest (i : Fin A.n) (y : A.Lˣ) (b : A.L) : Prop :=
  ∃ s : 𝓞 A.L, s ∉ P ∧ ∃ ξ : Dual (𝓞 A.L) (DeRhamFiber E (𝓞 A.L)), ∀ ρ,
    (ξ (l.change.T (LocalChange.entry A.φ ρ)) : A.L) =
      (s : A.L) * (b * ((y : A.L)⁻¹ * opposite A.transposeLabels l.G.m i ρ))

omit [IsGalois ℚ K] in
theorem reciprocalTest_iff (hp : P.IsPrime) (i : Fin A.n) (y : A.Lˣ) (b : A.L) :
    l.reciprocalTest i y b ↔
      integralAt A.φ P ((b * (y : A.L)⁻¹) • opposite A.transposeLabels l.G.m i) := by
  rw [l.change.membership A.φ hp]
  simp only [reciprocalTest,Pi.smul_apply,smul_eq_mul,mul_assoc]

end LocalLines

theorem common_denominators (i : Fin A.n) (x y : A.Lˣ) (a b : A.L) :
    (a ∈ rescaled x (cotangentIdeal A.τ A.φ A.C.lattice A.frame i) ∧
      b ∈ rescaled y⁻¹ (reciprocalIdeal A.transposeLabels A.φ A.D.lattice i)) ↔
      ∀ P : Ideal (𝓞 A.L), P.IsMaximal → ∀ l : A.LocalLines P, l.Paired →
        l.differentialTest i x a ∧ l.reciprocalTest i y b := by
  rw [differential_rescaled A.τ A.φ A.frame A.C.fg,reciprocalIdeal_eq,mem_rescaled,
    opposite_fractional A.transposeLabels A.φ A.transpose_frame A.D.fg
      (dualLabel_involution.injective.comp A.distinct),Units.val_inv_eq_inv_val]
  constructor
  · rintro ⟨ha,hb⟩ P hp l _
    exact ⟨ha P hp l.F,(l.reciprocalTest_iff hp.isPrime i y b).mpr (hb P hp l.G)⟩
  · intro h
    constructor
    · intro P hp F
      obtain ⟨l,_⟩ := A.paired_local_lines P hp
      let m : A.LocalLines P := {l with F := F}
      exact (h P hp m (m.paired hp.isPrime)).1
    · intro P hp G
      obtain ⟨l,_⟩ := A.paired_local_lines P hp
      let m : A.LocalLines P := {l with G := G}
      exact (m.reciprocalTest_iff hp.isPrime i y b).mp (h P hp m (m.paired hp.isPrime)).2

end Colmez.CMModel
