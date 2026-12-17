import ColmezArithmetic.RankPairKernels

/-!
# Evaluating two actual upper edges on a joint finite tensor

Simultaneous scaling passes through both kernels. Acting on the
outgoing factor of a possibly non-pure tensor has the same effect
as translating the output of the two lifts.
-/
noncomputable section
open New New.Space New.Kernel NumberField SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankScalar Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ)

abbrev EdgeData (i : ℕ) : Type := ↥(s.arrowSpace i).finitePart

abbrev PairData (j : ℕ) := s.EdgeData (2*j) ⊗[ℂ] s.EdgeData (2*j+1)

abbrev UpperAt (j : ℕ) : Type := ↥(s.upperForms hx (2*j))

def applyPair (j : ℕ) : s.PairData j →ₗ[ℂ] s.UpperAt hx j →ₗ[ℂ] s.UpperAt hx (j+1) :=
  TensorChain.liftInPairs (M := fun i ↦ ↥(s.upperForms hx i)) (S := s.EdgeData)
    (fun i ↦ (s.upperEdge hx l hc M B g σ₀ i).lift) j

local notation "F" => s.applyPair hx l hc M B g σ₀
local notation "R₀" => s.upperTranslate hx l hc

set_option maxHeartbeats 900000 in
theorem applyPair_translate (j : ℕ) (hj : 2*(j+1) ≤ m x) (w : FinPlace s.L)
    (hw : w ∈ s.rowPlaces hx l hc) (d : s.PairData j) (φ : s.UpperAt hx j) :
    F j d (R₀ (2*j) w φ) = R₀ (2*(j+1)) w (F j d φ) := by
  induction d using TensorProduct.inductionOn with
  | tmul f h =>
    exact (congrArg ((s.upperEdge hx l hc M B g σ₀ (2*j+1)).lift h)
        (s.upperEdge_translate hx l hc M B g σ₀ (2*j) (by omega) w hw f φ)).trans
      (s.upperEdge_translate hx l hc M B g σ₀ (2*j+1) (by omega) w hw h _)
  | add d e hd he => simp only [map_add, LinearMap.add_apply, hd, he]

def outgoing (j : ℕ) (w : FinPlace s.L) : Module.End ℂ (s.PairData j) :=
  TensorProduct.map LinearMap.id ((s.upperEdge hx l hc M B g σ₀ (2*j+1)).ω
    (1,s.upperUnit hx l hc (2*(j+1)) w))

set_option maxHeartbeats 900000 in
theorem applyPair_outgoing (j : ℕ) (w : FinPlace s.L) (d : s.PairData j) (φ : s.UpperAt hx j) :
    F j (s.outgoing hx l hc M B g σ₀ j w d) φ = R₀ (2*(j+1)) w (F j d φ) := by
  induction d using TensorProduct.inductionOn with
  | tmul f h =>
    have he := (s.upperEdge hx l hc M B g σ₀ (2*j+1)).lift_equivariant
      1 (s.upperUnit hx l hc (2*(j+1)) w) h ((s.upperEdge hx l hc M B g σ₀ (2*j)).lift f φ)
    rw [map_one, one_apply_eq_self] at he
    exact he
  | add d e hd he => simp only [map_add, LinearMap.add_apply, hd, he]

end Colmez.ChosenBottom.Stage
