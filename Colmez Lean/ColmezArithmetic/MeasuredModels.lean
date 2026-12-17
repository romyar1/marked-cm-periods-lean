import ColmezArithmetic.MeasuredHodge
import ColmezArithmetic.MeasuredLattices

/-!
# Computing the finite correction on the two integral tensor modules

The first ideal tests the coordinate on the actual local orbit map
by membership in the scalar dual. The other ideal tests membership of
the reciprocal coordinate vector in the tensor algebra itself. The
opposite mark uses the transpose action, so its labels are conjugated.
-/
noncomputable section
open NumberField Module New.Colmez SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez
namespace Measured

variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [DecidableEq ι]
    (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L) (M : Submodule (𝓞 L) (ι → L))

def cotangentIdeal (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (i : ι) : Ideal (𝓞 L) :=
  Ideal.span {a : 𝓞 L | ∀ P : Ideal (𝓞 L), P.IsMaximal →
    ∀ F : LocalFrame (fun j => φ.comp (τ j)) M P, ∃ s : 𝓞 L, s ∉ P ∧
      ∃ ξ : Dual (𝓞 L) (DeRhamFiber E (𝓞 L)), ∀ r, (ξ r : L) =
        (s : L) * ((a : L) * (tensorOrbit τ φ (τ i) F hM r).val i)}

def reciprocalIdeal (i : ι) : Ideal (𝓞 L) :=
  Ideal.span {a : 𝓞 L | ∀ P : Ideal (𝓞 L), P.IsMaximal →
    ∀ F : LocalFrame (fun j => φ.comp (τ j)) M P, ∃ s : 𝓞 L, s ∉ P ∧
      ∃ r : DeRhamFiber E (𝓞 L), ∀ ρ, (tensorValues E φ r ρ : L) =
        (s : L) * ((a : L) * opposite τ F.m i ρ)}

theorem cotangentIdeal_eq (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (i : ι) :
    cotangentIdeal τ φ M hM i = dualDenom τ φ M i := by
  simp only [dualDenom, dualIntegralAt_tensor]
  rfl

omit [IsGalois ℚ K] [DecidableEq ι] in
theorem reciprocalIdeal_eq (i : ι) :
    reciprocalIdeal τ φ M i = oppositeDenom τ φ M i := by
  simp only [oppositeDenom, integralAt_tensor]
  rfl

theorem tensor_denominators [Fintype ι] (hτ : Function.Injective τ)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG) (i : ι) :
    cotangentIdeal τ φ M hM i * reciprocalIdeal τ φ M i =
      (fullIdeal (τ i)).map (integralLabel φ) := by
  rw [cotangentIdeal_eq,reciprocalIdeal_eq,dual_mul_opposite τ φ hτ hM hfg]

end Measured

open Measured
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel η S)

theorem CMModel.paired_hodge :
    IntegralHodge (fun j => A.φ.comp (A.τ j)) A.C.lattice A.frame.stable ∧
    IntegralHodge (fun j => A.φ.comp (A.transposeLabels j)) A.D.lattice A.transpose_frame.stable := by
  have hn := finrank_pos (R := ℚ) (M := E)
  have hn' : 0 < A.n := by have h := A.size; omega
  let ρ := A.τ ⟨0,hn'⟩
  exact ⟨hodge_of_frame A.τ A.φ ρ A.frame A.C.fg,
    hodge_of_frame A.transposeLabels A.φ ρ A.transpose_frame A.D.fg⟩

theorem markedPeriod_eq_tensors (ha : A.Compatible) (b : A.Betti) (i : Fin A.n) (x y : A.Lˣ) :
    markedPeriod S (η.comp (A.τ i)) =
      (((b.ratio i x y - ((elementLog x - idealLog (cotangentIdeal A.τ A.φ A.C.lattice A.frame i)) -
        (-elementLog y - idealLog (reciprocalIdeal A.transposeLabels A.φ A.D.lattice i)))) / 2 : ℝ) : ℂ) := by
  rw [cotangentIdeal_eq,reciprocalIdeal_eq,markedPeriod_eq_lattices A ha b i x y]

end Colmez
