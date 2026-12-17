import ColmezArithmetic.GoodPull

/-!
# Cube, adjunction and square identities on integral formal coordinates
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed Ordinary

variable {K I σ : Type} [NormedField K] [Fintype I]
    {F : MvPowerSeries I K} {X Y Z : I → MvPowerSeries σ K}

def Cubical (F : MvPowerSeries I K) : Prop :=
  ∃ V : MvPowerSeries (Triple I) K, V.constantCoeff = 1 ∧ Integral V ∧ Ordinary.Cube F V

def Adjoint (F : MvPowerSeries I K) (a b : I → K) : Prop :=
  ∃ V : MvPowerSeries (Triple I) K, V.constantCoeff = 1 ∧ Integral V ∧ Ordinary.Adjunction F V a b

def SquareLaw (F : MvPowerSeries I K) : Prop :=
  Equivalent (rescale (fun _ => (2 : K)) F) (F ^ 4)

variable [IsUltrametricDist K]

theorem Cubical.add (h : Cubical F) (hf : F.constantCoeff = 1)
    (hx : Admissible X) (hy : Admissible Y) (hz : Admissible Z) :
    Equivalent (difference F (X + Y) Z) (difference F X Z * difference F Y Z) := by
  obtain ⟨V,hv,hV,h⟩ := h
  have he := congrArg (fun G => subst (blocks X Y Z) G) h
  simp only [subst_mul (hx.blocks hy hz).has,pull_blocks hx hy hz,act_one,act_zero,zero_add,
    add_zero] at he
  refine ⟨_,(origin_subst _ (hx.blocks hy hz).zero _).trans hv,
    integral_subst (hx.blocks hy hz) hV,?_⟩
  apply (((subst_unit hf (hx.add hy)).mul (subst_unit hf hz)).mul
    (((subst_unit hf hx).mul (subst_unit hf hz)).mul
      ((subst_unit hf hy).mul (subst_unit hf hz)))).mul_right_cancel
  rw [← mul_assoc, difference_mul hf (hx.add hy) hz]
  have hs := congrArg (fun W => W * F.subst Z) he
  calc
    _ = F.subst (X + Y + Z) * F.subst X * F.subst Y * F.subst Z * F.subst Z := by ac_rfl
    _ = _ := hs
    _ = V.subst (blocks X Y Z) * (F.subst (X + Y) * F.subst Z) *
        ((difference F X Z * (F.subst X * F.subst Z)) *
          (difference F Y Z * (F.subst Y * F.subst Z))) := by
        rw [difference_mul hf hx hz,difference_mul hf hy hz]
        ac_rfl
    _ = _ := by ac_rfl

theorem Adjoint.compare {a b : I → K} (h : Adjoint F a b) (hf : F.constantCoeff = 1)
    (hx : Admissible X) (hy : Admissible Y) :
    Equivalent (difference F (act a X) Y) (difference F X (act b Y)) := by
  obtain ⟨V,hv,hV,h⟩ := h
  have hz : Admissible (0 : I → MvPowerSeries σ K) := admissible_zero
  have he := congrArg (fun G => subst (blocks X Y 0) G) h
  simp only [subst_mul (hx.blocks hy hz).has,pull_blocks hx hy hz,act_one,act_zero,zero_add,
    add_zero] at he
  refine ⟨_,(origin_subst _ (hx.blocks hy hz).zero _).trans hv,
    integral_subst (hx.blocks hy hz) hV,?_⟩
  have h₁ := difference_act_mul hf hx hy a 1
  have h₂ := difference_act_mul hf hx hy 1 b
  rw [act_one] at h₁ h₂
  apply (((subst_act_unit hf hx a).mul (subst_unit hf hy)).mul
    ((subst_unit hf hx).mul (subst_act_unit hf hy b))).mul_right_cancel
  rw [← mul_assoc,h₁,← mul_assoc]
  calc
    _ = _ := he
    _ = V.subst (blocks X Y 0) *
        (difference F X (act b Y) * (F.subst X * F.subst (act b Y))) *
        (F.subst (act a X) * F.subst Y) := by rw [h₂]; ac_rfl
    _ = _ := by ac_rfl

theorem SquareLaw.compare (h : SquareLaw F) (hf : F.constantCoeff = 1) (hx : Admissible X) :
    Equivalent (difference F X X) (F.subst X ^ 2) := by
  have he := equiv_subst hx h
  rw [rescale_eq_subst,subst_comp_subst_apply (HasSubst.smul_X _) hx.has,subst_pow hx.has] at he
  have heq : (fun i => (((fun _ : I => (2 : K)) • MvPowerSeries.X :
      I → MvPowerSeries I K) i).subst X) = X + X := by
    funext i
    simp [MvPowerSeries.smul_eq_C_mul,subst_add hx.has,subst_X hx.has,map_ofNat,two_mul]
  rw [heq] at he
  obtain ⟨V,hv,hV,he⟩ := he
  refine ⟨V,hv,hV,?_⟩
  apply ((subst_unit hf hx).mul (subst_unit hf hx)).mul_right_cancel
  rw [difference_mul hf hx hx,he]
  ring

end Colmez.Local.Good
