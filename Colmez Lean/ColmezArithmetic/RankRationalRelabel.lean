import ColmezArithmetic.RankRelabelFrame
import ColmezArithmetic.RankBesselSeries

/-!
# Invariance of the rational kernel under reindexing

A single change of coordinates transports the principal indicator,
the real discrete-series coefficient and the summation index in
the rational kernel.
-/
noncomputable section
open New New.Space NumberField Matrix
open scoped Classical
namespace Colmez.RankChain.Relabel

variable {E ι ι' P : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') {ε : ι → ℤˣ} (V : Space E ι ε)
    (w : P → FinPlace E)

theorem principal_iff (g : Gf E ι) :
    finitePart e g ∈ levelOf w ⊥ ↔ g ∈ levelOf w ⊥ := by
  refine ⟨fun h ↦ ?_, principal e⟩
  have hg := (integral_iff e g).mp (mem_levelOf.mp h).1
  refine mem_levelOf.mpr ⟨hg, Subgroup.mem_bot.mpr ?_⟩
  funext p
  have he : stdLevel.reduceAt (w p) ⟨finitePart e g, integral e hg⟩ = 1 :=
    congrFun (Subgroup.mem_bot.mp (mem_levelOf.mp h).2) p
  refine (reindexGL e).injective ?_
  exact (reduce e (w p) ⟨g,hg⟩).symm.trans (he.trans (map_one (reindexGL e)).symm)

theorem indicator (g : Gf E ι) :
    (levelOf (n := ι') w ⊥ : Set (Gf E ι')).indicator (1 : Gf E ι' → ℂ) (finitePart e g) =
      (levelOf (n := ι) w ⊥ : Set (Gf E ι)).indicator 1 g := by
  simp only [Set.indicator, SetLike.mem_coe, principal_iff, Pi.one_apply]

theorem kernelTerm (l : InfinitePlace E → ι → ℤ) (h x : G E ε) (γ : V.Γ) :
    rationalTerm (typeKernel (fun v ↦ l v ∘ e.symm) (ε ∘ e.symm)) (levelOf w ⊥)
      (V.reindex e rfl) (G.reindex e rfl h) (G.reindex e rfl x) (rationalEquiv e V γ) =
    rationalTerm (typeKernel l ε) (levelOf w ⊥) V h x γ := by
  have hc : (rationalEquiv e V γ).val = G.reindex e rfl γ.val := rfl
  unfold rationalTerm
  rw [hc, ← map_inv, ← map_mul, ← map_mul]
  let g := h⁻¹ * γ.val * x
  have hg : G.reindex e rfl g = (arch e ε g.1,finitePart e g.2) := adelic e g.1 g.2
  rw [hg, arch_kernel]
  exact congrArg (typeKernel l ε g.1 * ·) (indicator e w g.2)

theorem rationalKernel_eq (l : InfinitePlace E → ι → ℤ) (h x : G E ε) :
    rationalKernel (typeKernel (fun v ↦ l v ∘ e.symm) (ε ∘ e.symm)) (levelOf w ⊥)
      (V.reindex e rfl) (G.reindex e rfl h) (G.reindex e rfl x) =
    rationalKernel (typeKernel l ε) (levelOf w ⊥) V h x := by
  unfold rationalKernel
  rw [← (rationalEquiv e V).toEquiv.tsum_eq]
  exact congrArg star (tsum_congr (kernelTerm e V w l h x))

end Colmez.RankChain.Relabel
