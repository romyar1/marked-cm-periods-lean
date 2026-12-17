import ColmezArithmetic.TerminalLocalShift
import ColmezArithmetic.SeparationVacuumAscent

/-!
# Rational displacements and a denominator prime to the residue characteristic

Adapted to arbitrary CM fields and their integral multipliers from
Axiom Math, c578e9b1, Apache 2.0, `New/Derivatives/Vacuum/StandardDataProducts.lean`.
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Space New.WeilData NumberField Colmez.Terminal
open scoped Classical

variable {E n : Type} [Field E] [CMType E] [Fintype n] {p : ℕ} [Fact p.Prime]

theorem clear_local {x : n → 𝔸f E} (hx : x ∈ localPeriods n p 1) :
    ∃ m : ℕ, p.Coprime m ∧ ∀ c : n, m * x c ∈ Ô E := by
  have hp : p.Prime := Fact.out
  obtain ⟨m₀,hm₀,hclear⟩ := exists_forall_mul_mem_Ô x
  obtain ⟨e,m,hm,rfl⟩ : ∃ e m : ℕ, ¬p ∣ m ∧ m₀ = p ^ e * m :=
    WfDvdMonoid.max_power_factor hm₀ hp
  refine ⟨m,hp.coprime_iff_not_dvd.2 hm,fun c => mem_Ô.2 fun u => ?_⟩
  by_cases hu : (p : 𝓞 E) ∈ u.asIdeal
  · simpa using nsmul_mem hx m c u hu
  · have hunit : Valued.v (p : LocField u) = 1 := by simpa using v_algebraMap_eq_one hu
    simpa [hunit] using mem_Ô.1 (hclear c) u

variable [WeilData E] [DecidableEq n]

theorem clear_translation {ε : n → ℤˣ} {V : Space E n ε} {F : 𝒮 V} (hF : F ∈ V.finitePart)
    {δ : 𝓞 E} {x : n → 𝔸f E}
    (hx : x ∈ localPeriods n p (algebraMap E (𝔸f E) (δ : E))) :
    ∃ (γ : n → E) (m : ℕ), V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F ∧
      p.Coprime m ∧ ((m : E) * (δ : E)) • γ ∈ idealLattice E n := by
  obtain ⟨γ,hγ,htranslate⟩ := exists_finiteImage_approx hF x
  have hi : finiteImage γ ∈ localPeriods n p (algebraMap E (𝔸f E) (δ : E)) := by
    have h := (localPeriods n p (algebraMap E (𝔸f E) (δ : E))).add_mem
      (lattice_le_local (algebraMap_mem_Ô.mpr δ.prop) hγ) hx
    rw [sub_add_cancel] at h
    exact h
  have hs : finiteImage (fun c => (δ : E) * γ c) ∈ localPeriods n p 1 := fun c u hu => by
    simpa [finiteImage,mul_left_comm,mul_assoc] using hi c u hu
  obtain ⟨m,hm,hclear⟩ := clear_local hs
  refine ⟨γ,m,htranslate,hm,fun c => ?_⟩
  simpa [finiteImage,mul_assoc,mul_left_comm] using hclear c


end Colmez.Local.FrameReading
