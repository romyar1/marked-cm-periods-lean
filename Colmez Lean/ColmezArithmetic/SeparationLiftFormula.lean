import ColmezArithmetic.SeparationLiftStage

/-!
# One integral presentation for every column of the upper image

The data below have no class tuple, test vector or evaluation point.
The class expansion follows from the equivariance of the actual
kernel integrals, before transporting any of the jets.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Real Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l) (b₀ : s.Branch hx l)
    [WeilData s.L] {𝔪 : Modulus s.L} (u : Auxiliary 𝔪 (m x))
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ)

attribute [local instance] LevelsData.classes
local instance (l : s.Levels) : NeZero l.N := ⟨l.terminal.prime.ne_zero⟩

/-- One translation family for all source vectors. The gluing index
contributes no additional coefficient. -/
structure UpperTensor where
  Z : Type
  [external : Fintype Z]
  ψ : Z → ℂ
  δ : s.External hx l Z → s.Displacements
  fixed : LiftSum.Fixed (s.upperKernels hx l d b₀ u M B g σ₀)
    (LiftSum.weighted (s.diagram hx).m (fun t : s.External hx l Z => ψ t.1)
      (fun t => s.vacua c (δ t)))
  coefficients : ∀ ρ : ℂ ≃+* ℂ, (∑ z, ‖ρ (ψ z)‖) ≤
    ((l.p₀ * l.p₁ : ℕ) : ℝ) ^ (3 * s.f * m x * rankMax x ^ 2)

attribute [local instance] UpperTensor.external

variable (T : s.UpperTensor hx l d b₀ u M B g σ₀ c) [∀ r, IsLevel (d.L r)]

/-- The unexpanded image is the actual iterated integral restricted
along the last block inclusion, followed by the selected branch. -/
def upperImage (φ : s.InitialForm hx) (p : s.Points) : s.Output hx → ℂ :=
  s.branchLinear hx l b₀ ((LiftSum.integrated (s.upperKernels hx l d b₀ u M B g σ₀)
    (LiftSum.weighted (s.diagram hx).m (fun t : s.External hx l T.Z => T.ψ t.1)
      (fun t => s.vacua c (T.δ t))) φ).val (s.embedLast hx p))

variable (hfree : ∀ r < m x, ∀ z, classAut stdRatPoints (d.L r) z = ⊥)
    (φ : s.InitialForm hx)
    (hφ : φ ∈ levelSpace (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0)) (d.L 0))

include hfree hφ in
set_option maxHeartbeats 1200000 in
theorem upperImage_sum (p : s.Points) :
    s.upperImage hx l d b₀ u M B g σ₀ c T φ p =
      ∑ t : s.Summands hx l d T.Z, T.ψ t.1 • s.term hx l b₀ (RingHom.id ℂ)
        (s.iterate hx l d b₀ u M B g σ₀ c
          (s.classRoute hx l d (T.δ (t.1,t.2.1)) p t.2.2)
          (φ.val (s.classPoints hx l d p t.2.2 0)) (s.diagram hx).m) := by
  have he := LiftSum.expand_tensor (s.upperKernels hx l d b₀ u M B g σ₀) T.fixed
    (s.branchLinear hx l b₀) (fun i hi => hfree i (by rwa [← (s.grid hx).1])) hφ
    (s.terminalPoints hx p)
  have ht : s.terminalPoints hx p (s.diagram hx).m = s.embedLast hx p := by simp [terminalPoints]
  rw [ht] at he
  refine he.trans ?_
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => sum_congr ?_ fun q _ => ?_
  · ext q; simp
  · rw [branchLinear_apply]
    exact congrArg (fun v => T.ψ z • s.term hx l b₀ (RingHom.id ℂ) v)
      (s.path_iterate hx l d b₀ u M B g σ₀ c (T.δ (z,w)) φ p q (s.grid hx).1.le)

variable {n : ℕ} (y : Fin n → s.Points → s.Output hx → B.L) {i : Fin n}
    (short : ∀ (ρ : ℂ ≃+* ℂ) z, weylNormSq (ρ ∘ φ.val z) ≤ s.rawShort)
    (image : ∀ p, σ₀ ∘ y i p = s.upperImage hx l d b₀ u M B g σ₀ c T φ p)

include hfree hφ short image in
/-- The scalar identity and all the class representatives in the
original complex fibre are obtained from the iterated lift. -/
def formula_of_lift : s.Formula hx l d b₀ u M B g y σ₀ c i where
  Z := T.Z
  ψ := T.ψ
  route := fun p t => s.classRoute hx l d (T.δ (t.1,t.2.1)) p t.2.2
  source := fun p t => φ.val (s.classPoints hx l d p t.2.2 0)
  identity := fun p => (image p).trans
    (s.upperImage_sum hx l d b₀ u M B g σ₀ c T hfree φ hφ p)
  coefficients := T.coefficients
  short := fun ρ _ _ => short ρ _

include hfree hφ short image in
theorem classSum_of_lift (A : CMModel (ω.comp j) S) (D : Budget a) (v : (B.L →+* ℂ) → ℝ)
    (ht : s.Transports M B g v σ₀ c) (σ : B.L →+* ℂ) :
    Nonempty (s.ClassSum hx l d b₀ M B g A D v y σ i) :=
  s.classSum_of_formula hx l d b₀ u M B g A D v y σ₀ c ht
    (s.formula_of_lift hx l d b₀ u M B g σ₀ c T hfree φ hφ y short image) σ

end Colmez.ChosenBottom.Stage
