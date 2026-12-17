import ColmezArithmetic.GoodMultiplication
import ColmezArithmetic.GoodLine

/-!
# The square comparison from the smooth cube and inversion identities
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed Ordinary

variable {K I σ : Type} [NormedField K] [IsUltrametricDist K] [Fintype I]
    {F : MvPowerSeries I K} {Z : I → MvPowerSeries σ K}

def SymmetricFrame (F : MvPowerSeries I K) : Prop :=
  ∃ V : MvPowerSeries (Triple I) K, V.constantCoeff = 1 ∧ Integral V ∧ Ordinary.Inversion F V

omit [Fintype I] [IsUltrametricDist K] in
theorem Admissible.neg (hz : Admissible Z) : Admissible (-Z) := by
  refine ⟨fun i => by simp [hz.zero],fun i d => ?_⟩
  simpa using hz.integral i d

omit [Fintype I] [IsUltrametricDist K] in
theorem act_neg_one (Z : I → MvPowerSeries σ K) : act (-1) Z = -Z := by
  funext i; simp [act]

theorem SymmetricFrame.negative (h : SymmetricFrame F) (hz : Admissible Z) :
    Equivalent (F.subst (-Z)) (F.subst Z) := by
  obtain ⟨V,hv,hV,h⟩ := h
  have he := congrArg (fun G => subst (blocks Z Z (-Z)) G) h
  simp only [subst_mul (hz.blocks hz hz.neg).has,pull_blocks hz hz hz.neg,
    act_neg_one,act_one,act_zero,add_zero] at he
  exact ⟨_,(origin_subst _ (hz.blocks hz hz.neg).zero _).trans hv,
    integral_subst (hz.blocks hz hz.neg) hV,he⟩

/-- Apply the cubical identity at (Z,Z,−Z). -/
theorem double_comparison (hf : F.constantCoeff = 1) (hc : Cubical F)
    (hs : SymmetricFrame F) (hz : Admissible Z) :
    Equivalent (F.subst (Z + Z)) (F.subst Z ^ 4) := by
  classical
  obtain ⟨V,hv,hV,h⟩ := hc
  have he := congrArg (fun G => subst (blocks Z Z (-Z)) G) h
  simp only [subst_mul (hz.blocks hz hz.neg).has,pull_blocks hz hz hz.neg,
    act_one,act_zero,zero_add,add_zero,add_neg_cancel,add_neg_cancel_right,
    subst_zero_eq_C_constantCoeff,hf,map_one,mul_one] at he
  have heq : Equivalent (F.subst Z * F.subst Z * F.subst Z * F.subst (-Z))
      (F.subst (Z + Z)) :=
    ⟨_,(origin_subst _ (hz.blocks hz hz.neg).zero _).trans hv,
      integral_subst (hz.blocks hz hz.neg) hV,he⟩
  refine heq.symm.trans ?_
  rw [show F.subst Z ^ 4 = F.subst Z * F.subst Z * F.subst Z * F.subst Z by ring]
  exact (Equivalent.refl _).mul (hs.negative hz)

theorem square_of_inversion (hf : F.constantCoeff = 1) (hc : Cubical F)
    (hs : SymmetricFrame F) : SquareLaw F := by
  classical
  have hx : Admissible (X : I → MvPowerSeries I K) := by
    refine ⟨fun i => by simp,fun i d => ?_⟩
    rw [coeff_X]; split <;> simp
  have he : (fun _ : I => (2 : K)) • (X : I → MvPowerSeries I K) = X + X := by
    funext i; simp [MvPowerSeries.smul_eq_C_mul,map_ofNat,two_mul]
  rw [SquareLaw,rescale_eq_subst,he]
  simpa only [subst_self,id_eq] using double_comparison hf hc hs hx

end Colmez.Local.Good
