import ColmezArithmetic.BostTransfer

/-!
# Equipping a CM extension with a bounded scale
-/

noncomputable section
namespace Colmez.Vacuum

open New New.Space NumberField Real Finset
open scoped Classical Pointwise

variable {E F J : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    [Fintype J] {H : ℝ} {m : ℕ}

theorem PullSystem.scale (D : PullSystem E F J m) (S : Host F H) (hm : m ≠ 0) :
    BoundedScale E (2 * Fintype.card (InfinitePlace E) * log (2 * m : ℕ) +
      Fintype.card J * H) := by
  let V := stdSpace E Unit
  have hN : 2 * m ≠ 0 := mul_ne_zero (by decide) hm
  obtain ⟨f,hf,he⟩ := V.exists_entireTheta_eq_of_isThetaFunction
    (δ := ((2*m : ℕ) : E)) (N := (2*m)*(2*m)) (by rw [map_natCast]; exact natCast_mem (Ô E) _) (mul_ne_zero hN hN)
    (by simp) (D.theta S)
  have hn : f ≠ 0 := by
    intro e
    apply D.nonzero S
    rw [← he,e,← entireThetaHom_apply,map_zero]
    rfl
  have hval (x : Unit → 𝔸f E) : ∃ y : J → Unit → F,
      f (finVec x) = ∏ j, ratShift (y j) S.G 0 := by
    obtain ⟨γ,hγ⟩ := (V.range_apply_finVec_eq_range_ratShift_entireTheta hf).subset ⟨x,rfl⟩
    change ratShift γ (entireTheta f) 0 = f (finVec x) at hγ
    rw [← hγ,he]
    exact D.values S γ
  refine boundedScale_of_section hN hn (by rw [he]; exact D.theta S) ?_ ?_
  · intro p _ _ x
    obtain ⟨y,hy⟩ := hval x
    rw [hy,map_prod,norm_prod]
    calc
      _ ≤ ∏ _ : J, (1 : ℝ) := by gcongr with j; exact S.integral p (y j)
      _ = 1 := by simp
  · intro ρ x
    obtain ⟨y,hy⟩ := hval x
    rw [hy,map_prod,norm_prod,exp_nat_mul,← card_univ,← prod_const]
    gcongr with j
    exact S.bounded ρ (y j)

end Colmez.Vacuum
