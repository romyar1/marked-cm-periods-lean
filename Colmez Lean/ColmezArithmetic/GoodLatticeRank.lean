import SharedLean.CM.Reduction
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Bounding the dimension of the reduced Lie lattice by its ambient dimension
-/

noncomputable section
namespace Colmez.Local.Good

open Module NumberField SharedLean.CM
open scoped Classical
attribute [local instance] Ideal.Quotient.field

variable {L U : Type} [Field L] [NumberField L] [Fintype U]

/-- Reduction of a finite torsion-free module over a Dedekind
domain preserves rank at every maximal ideal. -/
theorem lattice_fibre_rank {R V : Type} [CommRing R] [IsDomain R]
    [AddCommGroup V] [Module R V] [Module.Flat R V] [Module.Finite R V]
    (P : Ideal R) [P.IsMaximal] :
    finrank (R ⧸ P) (V ⧸ (P • ⊤ : Submodule R V)) = finrank R V := by
  let q : PrimeSpectrum (R ⧸ P) := ⟨⊥,inferInstance⟩
  have he := Module.rankAtStalk_isBaseChange (quotient_baseChange (M := V) P) q
  rw [Module.rankAtStalk_eq_finrank_of_free,Module.rankAtStalk_eq,
    Ideal.finrank_fiber_eq_finrank] at he
  exact he

theorem lattice_fibre_le (M : Submodule (𝓞 L) (U → L)) (hM : M.FG)
    (P : Ideal (𝓞 L)) [P.IsMaximal] :
    finrank (𝓞 L ⧸ P) (M ⧸ (P • ⊤ : Submodule (𝓞 L) M)) ≤ Fintype.card U := by
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hM
  rw [lattice_fibre_rank]
  have he : Module.rank (𝓞 L) (U → L) < Cardinal.aleph0 := by
    rw [← IsFractionRing.rank_right_eq (𝓞 L) L]
    exact Module.rank_lt_aleph0 L _
  have h : finrank (𝓞 L) M ≤ finrank (𝓞 L) (U → L) := Cardinal.toNat_le_toNat M.rank_le he
  rw [← IsFractionRing.finrank_right_eq (𝓞 L) L (U → L)] at h
  simpa [Module.finrank_pi_fintype] using h

end Colmez.Local.Good
