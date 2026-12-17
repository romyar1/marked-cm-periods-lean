import ColmezArithmetic.RankGluedShift
import ColmezArithmetic.TerminalLocalShift

/-!
# The local period condition for an auxiliary displacement

The displacement uses the conjugate of the Fourier generator. Conjugating
the lattice condition once recovers the original auxiliary ideal, so every
element of that ideal clears the conjugate displacement. Conjugating back
gives the denominator in the ordinary-prime translated-jet argument.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.Seesaw

theorem clear_residue {E I : Type} [Field E] [CMType E] (𝔪 : Modulus E)
    {u : 𝓞 E} (hu : u ∈ 𝔪.ideal) (z : I → Ô E) :
    algebraMap E (𝔸f E) (star (u : E)) • residueDisplacement 𝔪 z ∈ stdLattice E I := by
  intro i
  have hd : star 𝔪.generator.val * residueDisplacement 𝔪 z i ∈ Ô E :=
    displacement_integral 𝔪 z i
  have he := star_mem_Ô hd
  rw [star_mul', star_star] at he
  have hp := (𝔪.isGenerator_generator.forall_smul_mem_iff _).mpr he u hu
  change algebraMap E (𝔸f E) (u : E) * star (residueDisplacement 𝔪 z i) ∈ Ô E at hp
  have h := star_mem_Ô hp
  rw [star_mul',star_star,star_algebraMap_finAdele] at h
  exact h

end Colmez.Seesaw
namespace Colmez.ChosenBottom.Stage
open Scales RankChain Terminal Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (z : s.AuxVector) (r : ℕ)

theorem auxShift_integral :
    algebraMap s.L (𝔸f s.L) (star ((s.branch hx l hc).aux : s.L)) •
      s.auxShift hx l hc z r ∈ stdLattice s.L (Cells x r) := by
  apply clear_residue (s.characters hx l hc).𝔪 _ (z r)
  rw [(s.characters hx l hc).ideal]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem auxShift_local (p : ℕ) :
    s.auxShift hx l hc z r ∈ localPeriods (Cells x r) p
      (algebraMap s.L (𝔸f s.L) (star ((s.branch hx l hc).aux : s.L))) :=
  fun i w _ ↦ mem_Ô.mp (s.auxShift_integral hx l hc z r i) w

end Colmez.ChosenBottom.Stage
