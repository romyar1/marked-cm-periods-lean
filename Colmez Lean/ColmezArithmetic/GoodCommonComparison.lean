import ColmezArithmetic.TerminalComparison
import ColmezArithmetic.GoodTerminalTaylor

/-!
# A single comparison on a countable family and removal of the column index
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New MvPowerSeries HodgeChart Colmez.Vacuum

local instance familyPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem comparison_family {L : Type} [Field L] [NumberField L] (σ : L →+* ℂ)
    (q : Nat.Primes) (ι : ℂ ≃+* PadicAlgCl q.val)
    {I J : Type} [Countable I] [Countable J] (V : J → MvPowerSeries I ℂ) :
    ∃ ξ : ℂ ≃+* ℂ_[q.val], complexPlace q (ι.toRingHom.comp σ) ξ = σ ∧
      ∀ j, MvPowerSeries.map ξ.toRingHom (V j) =
        MvPowerSeries.map (UniformSpace.Completion.coeRingHom.comp ι.toRingHom) (V j) := by
  obtain ⟨ξ,hξ⟩ := comparison_on_set ι ((Set.countable_range σ).union
    (Set.countable_range (fun i : J × (I →₀ ℕ) => coeff i.2 (V i.1))))
  refine ⟨ξ,?_,fun j => ?_⟩
  · apply RingHom.ext
    intro y
    apply ξ.symm_apply_eq.mpr
    exact (hξ (σ y) (Or.inl ⟨y,rfl⟩)).symm
  · ext i
    rw [coeff_map,coeff_map]
    exact hξ _ (Or.inr ⟨(j,i),rfl⟩)

theorem Taylor.rename {I J : Type} [Fintype I] [Fintype J] {V : MvPowerSeries I ℂ}
    {k : (I → ℂ) → ℂ} (h : Taylor V k) (e : I → J) :
    Taylor (MvPowerSeries.rename e V) (fun w => k (w ∘ e)) := by
  refine ⟨fun v => h.analytic (v ∘ e),fun v => ?_⟩
  rw [rayMap_apply,line_rename,← rayMap_apply,h.along]
  rfl


end Colmez.Local.FrameReading
