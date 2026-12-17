import ColmezArithmetic.WeylRational
import ColmezArithmetic.TerminalAdelicTest
import Colmez.Evaluation

/-!
# Simultaneous integral representatives of the evaluation matrix

A single rational translation for each point makes it integral
above a rational prime. Its matrix acts over the chosen normal field
and so the same change of rows can be used at both embeddings.
-/
noncomputable section
open New New.Space New.Gf NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Arch
variable {E n L : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Field L]
    [NumberField L] [IsGalois ℚ L]
    (σ : L →+* ℂ) (η : InfinitePlace E → E →+* L)
    (hη : ∀ t, σ.comp (η t) = New.Φ t)
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {I : Type} (y : I → Gf E n → WeylIndex n κ → L) (P : Finset (Gf E n))
    (F : I → AlgForm n κ e) (hy : ∀ i p a, σ (y i p a) = (F i).val p a)

include hη hy in
omit [NumberField L] [IsGalois ℚ L] in
set_option maxHeartbeats 650000 in
theorem translate_values (γ : (↥P) → U (stdSpace E n).J) :
    blocks (fun p => translateMatrix η κ e (γ p)) * evaluationMatrix y P =
      Matrix.of fun q i => y i (stdEmbFin (γ q.1) * q.1.val) q.2 := by
  ext ⟨p,a⟩ i
  rw [blocks_mul]
  apply σ.injective
  change (σ ∘ (translateMatrix η κ e (γ p) *ᵥ y i p.val)) a =
    σ (y i (stdEmbFin (γ p) * p.val) a)
  rw [Function.comp_apply,σ.map_mulVec,translate_complex σ η hη,hy]
  have h : σ ∘ y i p.val = (F i).val p.val := funext (hy i p.val)
  rw [h]
  exact congrFun ((F i).prop.2 (γ p) p.val).symm a

include hη hy in
set_option maxHeartbeats 750000 in
theorem integral_representatives (p : ℕ) [Fact p.Prime] :
    ∃ (W : Matrix (↥P × WeylIndex n κ) (↥P × WeylIndex n κ) L)
        (g : (↥P) → Gf E n),
      (W.map (conjugateAt σ))ᵀ * tensorGram L (stack (↥P) n κ) * W =
        tensorGram L (stack (↥P) n κ) ∧
      (∀ q, g q ∈ integralAbove n p) ∧
      W * evaluationMatrix y P = Matrix.of fun q i => y i (g q.1) q.2 := by
  choose γ hγ _ using fun q : (↥P) => exists_mul_mem_integralAbove p q.val 1
  refine ⟨blocks (fun q => translateMatrix η κ e (γ q)),fun q => stdEmbFin (γ q) * q.val,
    blocks_preserve _ _ (fun q => translate_gram σ η hη κ e (γ q)),hγ,?_⟩
  exact translate_values σ η hη y P F hy γ

end Colmez.Arch
