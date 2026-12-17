import ColmezArithmetic.SeparationLiftFormula

/-!
# The upper map on the finite-dimensional source

Keep the whole space of functions on the terminal group as target.
Linearity follows by writing the tensor integral as a sum of
composites. The evaluation points are chosen only after the rank
argument.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Module Finset
open scoped Classical
namespace Colmez
namespace LiftSum
variable {E : Type} [Field E] [CMType E] {n S : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (n i))}
    (k : ∀ i, Kernel (n i) (n (i + 1)) κ (e i) (e (i + 1)) (K i) (S i))
    [∀ i, IsLevel (K i)] {X : Type} [Fintype X]
    (r : ℕ) (ψ : X → ℂ) (f : X → ∀ i, S i)

def integralMap : AlgForm (n 0) κ (e 0) →ₗ[ℂ] AlgForm (n r) κ (e r) :=
  ∑ i, ψ i • chain k (f i) r

theorem integralMap_apply (φ : AlgForm (n 0) κ (e 0)) :
    integralMap k r ψ f φ = integrated k (weighted r ψ f) φ := by
  simp only [integralMap, integrated, weighted, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, TensorChain.lift_pure, chain]

end LiftSum

namespace ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l)

attribute [local instance] LevelsData.classes
local instance (l : s.Levels) : NeZero l.N := ⟨l.terminal.prime.ne_zero⟩

theorem source_finite : FiniteDimensional ℂ (s.sourceSpace hx l d) := by
  let F : s.sourceSpace hx l d →ₗ[ℂ] StdClasses (d.L 0) → s.Input hx 0 → ℂ :=
    evalClassReps (stdSpace s.L (Rows x 0)).embFin
      (weightRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0) (stdSpace s.L (Rows x 0)))
      d.χ Quot.out
  have hi : Function.Injective F := evalClassReps_injective Quot.out_eq
  exact Module.Finite.of_injective F hi

theorem source_dimension [IsLevel (d.L 0)] (hχ : d.χ = 1)
    (hfree : ∀ g, classAut stdRatPoints (d.L 0) g = ⊥) :
    finrank ℂ (s.sourceSpace hx l d) = s.dimension hx l d := by
  unfold sourceSpace dimension indices BasisIndex algFormRep
  rw [hχ, finrank_levelSpace_smoothFormRep hfree, Fintype.card_prod, Module.finrank_pi]
  exact congrArg (· * Fintype.card (s.Input hx 0))
    (Nat.card_eq_fintype_card (α := StdClasses (d.L 0)))

variable (b₀ : s.Branch hx l) [WeilData s.L] {𝔪 : Modulus s.L} (u : Auxiliary 𝔪 (m x))
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ)
    (T : s.UpperTensor hx l d b₀ u M B g σ₀ c) [∀ r, IsLevel (d.L r)]

attribute [local instance] UpperTensor.external

def upperMap : s.sourceSpace hx l d →ₗ[ℂ] s.Points → s.Output hx → ℂ :=
  let F := LiftSum.integralMap (s.upperKernels hx l d b₀ u M B g σ₀) (s.diagram hx).m
    (fun t : s.External hx l T.Z => T.ψ t.1) (fun t => s.vacua c (T.δ t))
  LinearMap.pi fun p => (s.branchLinear hx l b₀).comp
    (((LinearMap.proj (s.embedLast hx p)).comp
      (AlgForm (Rows x (s.diagram hx).m) (s.diagram hx).input
        ((s.diagram hx).sourceTwist (s.diagram hx).m)).subtype).comp
          (F.comp (s.sourceSpace hx l d).subtype))

theorem upperMap_apply (φ : s.sourceSpace hx l d) :
    s.upperMap hx l d b₀ u M B g σ₀ c T φ = s.upperImage hx l d b₀ u M B g σ₀ c T φ.val := by
  funext p
  simp only [upperMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply, LiftSum.integralMap_apply, upperImage]

theorem image_count {r : ℕ} (φ : Fin r → s.sourceSpace hx l d)
    (h : LinearIndependent ℂ (fun i => s.upperMap hx l d b₀ u M B g σ₀ c T (φ i))) :
    r ≤ finrank ℂ (s.sourceSpace hx l d) := by
  have := s.source_finite hx l d
  have hi : LinearIndependent ℂ φ := LinearIndependent.of_comp
    (s.upperMap hx l d b₀ u M B g σ₀ c T) h
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

end ChosenBottom.Stage
end Colmez
