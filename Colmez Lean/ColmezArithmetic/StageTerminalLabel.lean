import ColmezArithmetic.StageAdapted
import ColmezArithmetic.RankStageTensor

/-!
# The terminal embedding and the scalar of the actual branching map

The coefficient field of the adapted model can be larger than the
one used for the original theta integral. Extend the chosen embedding
of the splitting field through the adapted model. The labels and the
whole branching scalar then agree.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))

theorem terminal_embedding :
    ∃ ρ : B.L →+* s.CpN l, ∀ i, s.atLabel l M B ρ i = ι.toRingHom.comp (New.Φ i) := by
  let η := ω.comp M.ι
  let := B.φ.toAlgebra
  let := η.toAlgebra
  have : IsScalarTower ℚ M.M B.L := IsScalarTower.of_algebraMap_eq' B.φ.comp_algebraMap.symm
  let f : B.L →ₐ[M.M] ℂ := IsAlgClosed.lift
  refine ⟨ι.toRingHom.comp f.toRingHom,fun i => RingHom.ext fun u => ?_⟩
  change ι (f (B.φ (s.label M i u))) = ι (New.Φ i u)
  exact congrArg ι ((f.commutes (s.label M i u)).trans (AlgHom.congr_fun (s.label_spec M i) u))

theorem branch_at_terminal {ρ : B.L →+* s.CpN l}
    (hρ : ∀ i, s.atLabel l M B ρ i = ι.toRingHom.comp (New.Φ i)) :
    ι (s.branchScalar hx l hc) = ∏ i, s.terminalFactor hx l hc M B ρ i ^
      (((s.diagram hx).m : ℤ) * (s.diagram hx).H - (s.diagram hx).singles i) := by
  unfold branchScalar Arch.Restriction.scalar
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀,terminalFactor,hρ]
  rfl

set_option maxHeartbeats 850000 in
theorem terminal_restrict {ρ : B.L →+* s.CpN l}
    (hρ : ∀ i, s.atLabel l M B ρ i = ι.toRingHom.comp (New.Φ i))
    (v : s.Input hx (s.diagram hx).m → ℂ) :
    ι ∘ (s.branchScalar hx l hc • ((s.branch hx l hc).B.map (Int.cast : ℤ → ℂ) *ᵥ v)) =
      (∏ i, s.terminalFactor hx l hc M B ρ i ^
        (((s.diagram hx).m : ℤ) * (s.diagram hx).H - (s.diagram hx).singles i)) •
        ((s.branch hx l hc).B.map (Int.cast : ℤ → s.CpN l) *ᵥ (ι ∘ v)) := by
  rw [← s.branch_at_terminal hx l hc ι M B hρ]
  change _ = ι (s.branchScalar hx l hc) •
    ((s.branch hx l hc).B.map (Int.cast : ℤ → PadicAlgCl l.N) *ᵥ (ι ∘ v))
  funext i
  simp [mulVec,dotProduct]

end Colmez.ChosenBottom.Stage
