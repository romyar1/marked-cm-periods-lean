import ColmezArithmetic.RankTensorBoth
import ColmezArithmetic.RankTerminalIdele
import ColmezArithmetic.StageRational

/-!
# The upper lift as a bilinear map on the actual tensor chain

The terminal twist is identified once, without changing any values.
The prescribed external displacement sum then gives the stage integral
after applying its branching map. The algebraic factor used for that
restriction is nonzero.
-/
noncomputable section
open New New.Space New.Kernel NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ₀ c)

attribute [local instance] UpperTensor.external
local instance (l : s.Levels) : NeZero l.N := ⟨l.terminal.prime.ne_zero⟩

abbrev ChainData := TensorChain (fun r ↦ (s.arrowSpace r).finitePart) (s.diagram hx).m

abbrev UpperForm := AlgForm (Rows x (s.diagram hx).m) (s.diagram hx).input (s.diagram hx).twist

def analyticTensor : s.ChainData hx :=
  LiftSum.weighted (s.diagram hx).m (fun t : s.External hx l T₀.Z ↦ T₀.ψ t.1)
    (fun t ↦ s.vacua c (T₀.δ t))

def branchScalar : ℂ :=
  (s.diagram hx).scalar (fun i ↦ New.Φ i ((s.branch hx l hc).restrictionFactor : s.L))

omit [WeilData s.L] in
theorem branchScalar_ne_zero : s.branchScalar hx l hc ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _
    ((map_ne_zero (New.Φ i)).mpr (RankFilling.terminal_nonzero l.terminal.prime (s.branch hx l hc).restriction_norm))

def identifyTwist :
    AlgForm (Rows x (s.diagram hx).m) (s.diagram hx).input
        ((s.diagram hx).sourceTwist (s.diagram hx).m) →ₗ[ℂ] s.UpperForm hx :=
  Submodule.inclusion (le_of_eq (by rw [(s.diagram hx).final_twist]))

set_option maxHeartbeats 1000000 in
def upperLifted : s.ChainData hx →ₗ[ℂ] s.Source hx l hc →ₗ[ℂ] s.UpperForm hx :=
  let kernels := s.upperKernels hx l (s.levels hx l hc) (s.branch hx l hc)
    (s.characters hx l hc).u M B g σ₀
  let b := liftBoth (M := fun r ↦ ↥(AlgForm (Rows x r) (s.diagram hx).input
    ((s.diagram hx).sourceTwist r))) (S := fun r ↦ (s.arrowSpace r).finitePart)
    (fun r ↦ (kernels r).lift) (s.diagram hx).m
  { toFun := fun t ↦ (s.identifyTwist hx).comp
      ((b t).comp (s.sourceSpace hx l (s.levels hx l hc)).subtype)
    map_add' := by intro t t'; rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
    map_smul' := by intro z t; rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul]; rfl }

set_option maxHeartbeats 1100000 in
theorem integral_upperLifted (φ : s.Source hx l hc) (p : s.Points) :
    s.integral hx l hc M B g σ₀ c T₀ φ p =
      s.branchScalar hx l hc • ((s.branch hx l hc).B.map (Int.cast : ℤ → ℂ) *ᵥ
        (s.upperLifted hx l hc M B g σ₀ (s.analyticTensor hx l hc M B g σ₀ c T₀) φ).val
          (s.embedLast hx p)) := by
  rw [integral, upperMap_apply]
  rfl

end Colmez.ChosenBottom.Stage
