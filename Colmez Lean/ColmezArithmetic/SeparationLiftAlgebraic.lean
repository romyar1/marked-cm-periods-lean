import ColmezArithmetic.SeparationLiftOrbit
import ColmezArithmetic.SeparationLiftFormula

/-!
# Algebraic coordinates of the full upper integral

Expand the invariant tensor at any final adelic point, prior to the
last block restriction. Bounded orbits give algebraicity of both the
external scalars and the intermediate Schur coordinates.
-/

noncomputable section
open New New.Space New.Kernel NumberField SharedLean.CM Real Finset
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l) (b₀ : s.Branch hx l)
    [W : WeilData s.L] {𝔪 : Modulus s.L} (u : Auxiliary 𝔪 (m x))
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (A₀ : CMModel (ω.comp j) S) (D₀ : Budget a) (σ₀ : B.L →+* ℂ)
    (c : (B.L →+* ℂ) → ℂ) (D : Finset a.F)
    (h : s.RankOne M B g σ₀ c D) (hD : DecayRange a D x)

attribute [local instance] LevelsData.classes UpperTensor.external
local instance (l : s.Levels) : NeZero l.N := ⟨l.terminal.prime.ne_zero⟩

abbrev FinalForm := AlgForm (Rows x (s.diagram hx).m) (s.diagram hx).input
  ((s.diagram hx).sourceTwist (s.diagram hx).m)

variable (T : s.UpperTensor hx l d b₀ u M B g σ₀ (s.tensorPowers (c σ₀)))
    (φ : s.InitialForm hx)
    (hφ : ∀ (ρ : ℂ ≃+* ℂ) y, weylNormSq (ρ ∘ φ.val y) ≤ s.rawShort)

theorem external_algebraic (z : T.Z) : IsAlgebraic ℚ (T.ψ z) := by
  refine Short.algebraic_of_bounded (B := ((l.p₀ * l.p₁ : ℕ) : ℝ) ^
    (3 * s.f * m x * rankMax x ^ 2)) fun ρ => ?_
  exact (single_le_sum (f := fun z => ‖ρ (T.ψ z)‖) (fun _ _ => norm_nonneg _)
    (mem_univ z)).trans (T.coefficients ρ)

set_option maxHeartbeats 700000 in
theorem path_eq_iterate (δ : s.Displacements) (y : ∀ i, Gf s.L (Rows x i))
    {r : ℕ} (hr : r ≤ m x) :
    LiftSum.path (s.upperKernels hx l d b₀ u M B g σ₀) (s.vacua (s.tensorPowers (c σ₀)) δ) φ y r =
    s.iterate hx l d b₀ u M B g σ₀ (s.tensorPowers (c σ₀)) ⟨δ,y,fun i => y (i+1)⟩
      (φ.val (y 0)) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have he := ih (Nat.le_of_succ_le hr)
    unfold LiftSum.path at he ⊢
    have hr' : r < m x := hr
    rw [compUpTo_succ_apply, he, iterate, dite_eq_left hr', upperKernels, dite_eq_left hr']
    rfl

variable [∀ r, IsLevel (d.L r)]
    (hfree : ∀ r < m x, ∀ z, classAut stdRatPoints (d.L r) z = ⊥)
    (hlevel : φ ∈ levelSpace (algFormRep (s.diagram hx).input
      ((s.diagram hx).sourceTwist 0)) (d.L 0))

def wholeImage : s.FinalForm hx :=
  LiftSum.integrated (s.upperKernels hx l d b₀ u M B g σ₀)
    (LiftSum.weighted (s.diagram hx).m (fun t : s.External hx l T.Z => T.ψ t.1)
      (fun t => s.vacua (s.tensorPowers (c σ₀)) (T.δ t))) φ

include h hD hφ hfree hlevel A₀ D₀ in
set_option maxHeartbeats 1200000 in
theorem whole_algebraic (p : Gf s.L (Rows x (s.diagram hx).m))
    (i : s.Input hx (s.diagram hx).m) :
    IsAlgebraic ℚ ((s.wholeImage hx l d b₀ u M B g σ₀ c T φ).val p i) := by
  let y : ∀ r, Gf s.L (Rows x r) := Pi.mulSingle (s.diagram hx).m p
  have he := LiftSum.expand_tensor (s.upperKernels hx l d b₀ u M B g σ₀) T.fixed
    (LinearMap.id : (s.Input hx (s.diagram hx).m → ℂ) →ₗ[ℂ] _)
    (fun r hr => hfree r (by rwa [← (s.grid hx).1])) hlevel y
  have hy : y (s.diagram hx).m = p := by simp [y]
  rw [hy] at he
  simp only [LinearMap.id_apply] at he
  rw [wholeImage, he, ← mem_algebraicClosure_iff, Finset.sum_apply]
  refine sum_mem fun q _ => ?_
  rw [Finset.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  refine (algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr
    (s.external_algebraic hx l d b₀ u M B g σ₀ c T t.1)) ?_
  rw [mem_algebraicClosure_iff, s.path_eq_iterate hx l d b₀ u M B g σ₀ c φ _ _ (s.grid hx).1.le]
  exact s.iterate_algebraic hx l d b₀ u M B g A₀ D₀ σ₀ c D h hD _ _ (fun ρ => hφ ρ _)
    _ (s.grid hx).1.le i

end Colmez.ChosenBottom.Stage
