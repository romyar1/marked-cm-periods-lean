import ColmezArithmetic.GoodChart

/-!
# Integral changes of variables in the original smooth chart
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart

variable {p : ℕ} [Fact p.Prime] {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (f : I → J) (a : valRingCp p)

def along (i : I) : MvPowerSeries J ℂ_[p] := C (a : ℂ_[p]) * X (f i)

omit [Fintype I] [Fintype J] in
theorem along_zero (i : I) : constantCoeff (along f a i) = 0 := by simp [along]

omit [Fintype J] in
theorem along_has : HasSubst (along f a) := hasSubst_of_constantCoeff_zero (along_zero f a)

def change : MvPowerSeries I ℂ_[p] →ₐ[ℂ_[p]] MvPowerSeries J ℂ_[p] :=
  substAlgHom (along_has f a)

omit [Fintype J] in
@[simp] theorem change_origin (G : MvPowerSeries I ℂ_[p]) :
    constantCoeff (change f a G) = G.constantCoeff := by
  rw [change,substAlgHom_apply,origin_subst _ (along_zero f a)]

omit [Fintype J] in
theorem smooth_change {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)
    {v : T → MvPowerSeries J ℂ_[p]} (hv : ∀ i, (v i).constantCoeff = 0)
    (he : ∀ i, change f a (u i) = v i) {G : MvPowerSeries I ℂ_[p]}
    (hg : G ∈ functions u hu) : change f a G ∈ functions v hv := by
  obtain ⟨g,rfl⟩ := (mem_iff u hu).mp hg
  refine (mem_iff v hv).mpr ⟨g,?_⟩
  rw [change,substAlgHom_apply,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu)
    (along_has _ _)]
  simp only [change,substAlgHom_apply] at he
  simp_rw [he]

variable (A : Parameters I T p)

def changed : Parameters J T p where
  u i := change f a (A.u i)
  zero i := by rw [change_origin,A.zero]
  invariant i j := by
    classical
    let v := fun i => change f a (A.u i)
    have hv (i : T) : constantCoeff (v i) = 0 := (change_origin _ _ _).trans (A.zero i)
    change pderiv j (change f a (A.u i)) ∈ functions v hv
    rw [change,substAlgHom_apply,pderiv_subst (along_has f a)]
    apply (functions v hv).sum_mem
    intro k _
    apply (functions v hv).mul_mem
    · have he := smooth_change f a A.zero hv (fun _ => rfl) (A.invariant i k)
      rwa [change,substAlgHom_apply] at he
    rw [along,Derivation.leibniz,pderiv_C,smul_zero,add_zero,smul_eq_mul,pderiv_X,Pi.single_apply]
    split
    · rw [mul_one]; exact constant v hv a.property
    · rw [mul_zero]; exact zero_mem _

def copyMap (f : I → J) : Triple I → Triple J := Prod.map id f

theorem change_block (k : Fin 3) (G : MvPowerSeries I ℂ_[p]) :
    change (copyMap f) a (G.subst (block k)) = (change f a G).subst (block k) := by
  rw [change,change,substAlgHom_apply,substAlgHom_apply,
    subst_comp_subst_apply (block_subst _) (along_has _ _),
    subst_comp_subst_apply (along_has _ _) (block_subst _)]
  congr 1
  funext i
  rw [show block k i = (X (k,i) : MvPowerSeries (Triple I) ℂ_[p]) from rfl,
    subst_X (along_has _ _)]
  unfold along
  rw [subst_mul (block_subst _),subst_C,subst_X (block_subst _)]
  rfl

theorem change_comparison {V : MvPowerSeries (Triple I) ℂ_[p]} (hV : A.Comparison V) :
    (changed f a A).Comparison (change (copyMap f) a V) := by
  refine ⟨(change_origin _ _ _).trans hV.1,?_⟩
  exact smooth_change (copyMap f) a (triple_zero A.zero) (triple_zero (changed f a A).zero)
    (fun i => change_block f a i.1 (A.u i.2)) hV.2

end Colmez.Local.Good
